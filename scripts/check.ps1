$ErrorActionPreference = 'Stop'

# check.ps1 directly invokes the full verification and test suite (test.ps1).
& (Join-Path $PSScriptRoot 'test.ps1') -StrictNoSorry
if ($LASTEXITCODE -ne 0) {
    exit $LASTEXITCODE
}
