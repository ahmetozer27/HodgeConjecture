$ErrorActionPreference = 'Stop'

# check.ps1 doğrudan tam doğrulama ve test paketini (test.ps1) çalıştırır.
& (Join-Path $PSScriptRoot 'test.ps1') -StrictNoSorry
if ($LASTEXITCODE -ne 0) {
    exit $LASTEXITCODE
}
