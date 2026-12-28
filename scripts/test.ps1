param(
    [switch]$StrictNoSorry
)

$ErrorActionPreference = 'Stop'

if (-not $env:ELAN_HOME -and (Test-Path 'D:\Programlar\lean\elan')) {
    $env:ELAN_HOME = 'D:\Programlar\lean\elan'
}
if (-not $env:MATHLIB_CACHE_DIR -and (Test-Path 'D:\Programlar\lean\mathlib-cache')) {
    $env:MATHLIB_CACHE_DIR = 'D:\Programlar\lean\mathlib-cache'
}
if (-not $env:LAKE_CACHE_DIR -and (Test-Path 'D:\Programlar\lean\lake-cache')) {
    $env:LAKE_CACHE_DIR = 'D:\Programlar\lean\lake-cache'
}
if ($env:ELAN_HOME -and (Test-Path (Join-Path $env:ELAN_HOME 'bin'))) {
    $elanBin = Join-Path $env:ELAN_HOME 'bin'
    if ($env:PATH -notlike "*$elanBin*") {
        $env:PATH = "$elanBin;$env:PATH"
    }
}

$projectRoot = Split-Path -Parent $PSScriptRoot
Set-Location $projectRoot

$runsDir = Join-Path $projectRoot 'logs\runs'
if (-not (Test-Path $runsDir)) {
    New-Item -ItemType Directory -Path $runsDir -Force | Out-Null
}

$stamp = Get-Date -Format 'yyyyMMdd_HHmmss'
$logFile = Join-Path $runsDir "test_$stamp.log"
$latestLog = Join-Path $runsDir 'latest.log'

$logBuffer = [System.Collections.Generic.List[string]]::new()
function Log-Line {
    param([string]$Text)
    $logBuffer.Add($Text)
    [Console]::WriteLine($Text)
}

# Helper to invoke native tools safely in Windows PowerShell 5.1 without terminating on stderr
function Invoke-NativeLogged {
    param(
        [string]$Executable,
        [string[]]$Arguments
    )
    $prevPref = $ErrorActionPreference
    $ErrorActionPreference = 'Continue'
    try {
        $output = & $Executable @Arguments 2>&1
        $code = $LASTEXITCODE
    }
    finally {
        $ErrorActionPreference = $prevPref
    }
    foreach ($line in $output) {
        Log-Line "$line"
    }
    return [PSCustomObject]@{
        ExitCode = $code
        Lines    = $output
    }
}

$failed = $false
try {
    Log-Line "============================================================"
    Log-Line "HodgeConjecture Full Verification & Test Suite"
    Log-Line "Timestamp: $(Get-Date -Format 'yyyy-MM-dd HH:mm:ss')"
    Log-Line "============================================================"
    Log-Line "ELAN_HOME=$env:ELAN_HOME"
    Log-Line "MATHLIB_CACHE_DIR=$env:MATHLIB_CACHE_DIR"
    Log-Line "LAKE_CACHE_DIR=$env:LAKE_CACHE_DIR"
    $null = Invoke-NativeLogged 'lean' @('--version')
    $null = Invoke-NativeLogged 'lake' @('--version')

    Log-Line "`n=== [1/4] Building main library (HodgeConjecture) ==="
    $r1 = Invoke-NativeLogged 'lake' @('build', 'HodgeConjecture')
    if ($r1.ExitCode -ne 0) { throw "lake build HodgeConjecture failed (exit $($r1.ExitCode))" }

    Log-Line "`n=== [2/4] Building test suite (Tests) ==="
    $r2 = Invoke-NativeLogged 'lake' @('build', 'Tests')
    if ($r2.ExitCode -ne 0) { throw "lake build Tests failed (exit $($r2.ExitCode))" }

    Log-Line "`n=== [3/4] Running source sorry/axiom audit ==="
    $out3 = & (Join-Path $PSScriptRoot 'audit_sorries.ps1')
    foreach ($line in $out3) { Log-Line "$line" }
    if ($LASTEXITCODE -ne 0) { throw "audit_sorries.ps1 failed (exit $LASTEXITCODE)" }
    if ($StrictNoSorry -and ($out3 -join "`n") -match 'Sorries/admits found: ([1-9]\d*)') {
        throw "StrictNoSorry mode failed: sorry/admit detected!"
    }

    Log-Line "`n=== [4/4] Verifying kernel axioms (#print axioms) ==="
    $r4 = Invoke-NativeLogged 'lake' @('env', 'lean', (Join-Path $projectRoot 'Tests\AxiomCheck.lean'))
    if ($r4.ExitCode -ne 0) { throw "AxiomCheck.lean failed (exit $($r4.ExitCode))" }

    $allowedAxioms = @('propext', 'Classical.choice', 'Quot.sound')
    $forbiddenHits = @()
    $axiomText = ($r4.Lines -join "`n")
    $matches = [regex]::Matches($axiomText, "(?s)'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
    Log-Line "Verified theorem axiom reports: $($matches.Count)"
    foreach ($m in $matches) {
        $thmName = $m.Groups[1].Value
        $axList = $m.Groups[2].Value.Split(',') | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne '' }
        foreach ($ax in $axList) {
            if ($allowedAxioms -notcontains $ax) {
                $forbiddenHits += "$thmName --> disallowed axiom: $ax"
            }
        }
    }

    if ($forbiddenHits.Count -gt 0) {
        foreach ($hit in $forbiddenHits) { Log-Line "[FAIL] $hit" }
        throw "Kernel axiom check failed: disallowed axiom(s) detected!"
    }

    Log-Line "`n=== ALL TESTS & KERNEL CHECKS PASSED ==="
    Log-Line "Log saved to: $logFile"
}
catch {
    $failed = $true
    Log-Line "`n[ERROR] $_"
}
finally {
    $logText = ($logBuffer -join "`r`n") + "`r`n"
    Set-Content -Path $logFile -Value $logText -Encoding UTF8
    Set-Content -Path $latestLog -Value $logText -Encoding UTF8
}

if ($failed) {
    exit 1
}
