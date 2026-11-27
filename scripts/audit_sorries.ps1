$ErrorActionPreference = 'Stop'

$projectRoot = Split-Path -Parent $PSScriptRoot
Set-Location $projectRoot

Write-Output "=== Auditing Lean files for sorry / admit / custom axiom / opaque ==="
$leanFiles = @()
foreach ($dir in @('HodgeConjecture', 'Tests')) {
    $fullDir = Join-Path $projectRoot $dir
    if (Test-Path $fullDir) {
        $leanFiles += Get-ChildItem -Path $fullDir -Recurse -Filter '*.lean' -ErrorAction SilentlyContinue
    }
}
foreach ($rootFile in @('HodgeConjecture.lean', 'Tests.lean')) {
    $fullFile = Join-Path $projectRoot $rootFile
    if (Test-Path $fullFile) {
        $leanFiles += Get-Item $fullFile
    }
}

$sorryMatches = @()
$axiomMatches = @()
$opaqueMatches = @()

foreach ($file in $leanFiles) {
    $lines = Get-Content $file.FullName
    $blockDepth = 0
    for ($i = 0; $i -lt $lines.Count; $i++) {
        $raw = $lines[$i]
        $code = ""
        $idx = 0
        while ($idx -lt $raw.Length) {
            if ($blockDepth -eq 0 -and $idx + 1 -lt $raw.Length -and $raw.Substring($idx, 2) -eq '--') {
                break
            }
            if ($idx + 1 -lt $raw.Length -and $raw.Substring($idx, 2) -eq '/-') {
                $blockDepth++
                $idx += 2
                continue
            }
            if ($blockDepth -gt 0 -and $idx + 1 -lt $raw.Length -and $raw.Substring($idx, 2) -eq '-/') {
                $blockDepth--
                $idx += 2
                continue
            }
            if ($blockDepth -eq 0) {
                $code += $raw[$idx]
            }
            $idx++
        }

        if ([string]::IsNullOrWhiteSpace($code)) { continue }

        if ($code -match '\b(sorry|admit)\b') {
            $sorryMatches += "$($file.FullName):$($i + 1): $($code.Trim())"
        }
        if ($code -match '^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|local|scoped|noncomputable|unsafe|meta)\s+)*axiom\b') {
            $axiomMatches += "$($file.FullName):$($i + 1): $($code.Trim())"
        }
        if ($code -match '^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|local|scoped|noncomputable|unsafe|meta)\s+)*opaque\b') {
            $opaqueMatches += "$($file.FullName):$($i + 1): $($code.Trim())"
        }
    }
}

Write-Output "Total Lean source files scanned: $($leanFiles.Count)"
Write-Output "Custom axioms found: $($axiomMatches.Count)"
foreach ($m in $axiomMatches) { Write-Output "  [AXIOM] $m" }

Write-Output "Opaque declarations found: $($opaqueMatches.Count)"
foreach ($m in $opaqueMatches) { Write-Output "  [OPAQUE] $m" }

Write-Output "Sorries/admits found: $($sorryMatches.Count)"
foreach ($m in $sorryMatches) { Write-Output "  [SORRY] $m" }

if ($axiomMatches.Count -gt 0) {
    Write-Error "Audit failed: custom axioms are forbidden in HodgeConjecture!"
    exit 1
}
if ($opaqueMatches.Count -gt 0) {
    Write-Error "Audit failed: opaque declarations are forbidden in HodgeConjecture!"
    exit 1
}
