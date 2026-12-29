param(
    [Parameter(Mandatory = $true)]
    [ValidateSet('info', 'experiment', 'milestone', 'counterexample', 'solution',
                 'novel_theorem', 'novel_reduction', 'novel_counterexample', 'novel_conjecture')]
    [string]$Type,

    [Parameter(Mandatory = $true)]
    [string]$Title,

    [Parameter(Mandatory = $true)]
    [string]$Details,

    [string]$Theorem = '',
    [string]$File = '',
    [string]$Axioms = '',
    [string]$TestLog = '',
    [string]$NoveltyNote = ''
)

$ErrorActionPreference = 'Stop'
$projectRoot = Split-Path -Parent $PSScriptRoot
$researchLog = Join-Path $projectRoot 'logs\research_log.md'
$breakthroughLog = Join-Path $projectRoot 'logs\breakthroughs.md'
$novelLog = Join-Path $projectRoot 'logs\novel_discoveries.md'

$timestamp = Get-Date -Format 'yyyy-MM-dd HH:mm:ss'
$tag = $Type.ToUpperInvariant().Replace('_', '-')

$entryLines = @(
    "",
    "## [$timestamp] [$tag] $Title"
)
if (-not [string]::IsNullOrWhiteSpace($Theorem)) {
    $entryLines += "- **Theorem / Definition**: ``$Theorem``"
}
if (-not [string]::IsNullOrWhiteSpace($File)) {
    $entryLines += "- **File**: ``$File``"
}
if (-not [string]::IsNullOrWhiteSpace($Axioms)) {
    $entryLines += "- **Axiom Verification (`#print axioms`)**: ``$Axioms``"
}
if (-not [string]::IsNullOrWhiteSpace($TestLog)) {
    $entryLines += "- **Test Log**: ``$TestLog``"
}
if (-not [string]::IsNullOrWhiteSpace($NoveltyNote)) {
    $entryLines += "- **Novelty / Literature Distinction**: $NoveltyNote"
}
$entryLines += "- **Description**: $Details"

$entryText = ($entryLines -join "`r`n") + "`r`n"

Add-Content -Path $researchLog -Value $entryText -Encoding UTF8
Write-Output "Appended [$tag] entry to logs\research_log.md"

if ($Type -in @('milestone', 'counterexample', 'solution')) {
    Add-Content -Path $breakthroughLog -Value $entryText -Encoding UTF8
    Write-Output "Appended [$tag] entry to logs\breakthroughs.md"
}

if ($Type -in @('novel_theorem', 'novel_reduction', 'novel_counterexample', 'novel_conjecture')) {
    Add-Content -Path $novelLog -Value $entryText -Encoding UTF8
    Write-Output "Appended [$tag] entry to logs\novel_discoveries.md"
    if ($Type -in @('novel_theorem', 'novel_counterexample')) {
        Add-Content -Path $breakthroughLog -Value $entryText -Encoding UTF8
        Write-Output "Appended [$tag] entry to logs\breakthroughs.md"
    }
}
