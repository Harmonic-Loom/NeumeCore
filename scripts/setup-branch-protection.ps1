# 为 develop / main 配置 GitHub ruleset —— 服务端分支保护。
#
# 试验性豁免说明：
#   因本项目的试验性，默认不采取 Harmonic-Loom 组织的严格分支保护约束：
#   默认规则允许直接 push 到 develop 与 main（仅防止误删分支与强制推送）。
#   如需在退出试验期后恢复 Harmonic-Loom 组织规范（禁止直推、必须 PR 与 CI），
#   请显式传入 -EnforceOrgPolicy。
#
# 前置条件（二者其一）：
#   1) 仓库是公开仓库（GitHub Free 即可用 rulesets）；
#   2) 组织升级到 GitHub Team 或更高。
# 否则 GitHub 会返回 403 "Upgrade to GitHub Pro or make this repository public"。
#
# 用法：
#   pwsh scripts/setup-branch-protection.ps1                     # 试验期默认：允许直推 develop/main
#   pwsh scripts/setup-branch-protection.ps1 -EnforceOrgPolicy   # 恢复 Harmonic-Loom 组织严格约束
#
# 幂等：按 ruleset 名称匹配，存在则更新、不存在则创建。

[CmdletBinding()]
param(
  [string]$Repo,
  [int]$RequiredApprovals = 0,
  [switch]$EnforceOrgPolicy
)

$ErrorActionPreference = 'Stop'

if (-not $Repo) {
  $Repo = (gh repo view --json nameWithOwner --jq .nameWithOwner)
}
if (-not $Repo) { throw '无法确定仓库，请显式传入 -Repo owner/name。' }

$checks = @(
  @{ context = 'Lean kernel build + executable checks' },
  @{ context = 'Purity gate (no sorry / admit / custom axiom)' }
)

function New-RuleSetBody {
  param([string]$Name, [string]$Branch)

  $rules = @(
    @{ type = 'deletion' }
    @{ type = 'non_fast_forward' }
  )

  if ($EnforceOrgPolicy) {
    $rules += @(
      @{
        type       = 'pull_request'
        parameters = @{
          required_approving_review_count   = $RequiredApprovals
          dismiss_stale_reviews_on_push     = $true
          require_code_owner_review         = $false
          require_last_push_approval        = $false
          required_review_thread_resolution = $false
          allowed_merge_methods             = @('squash', 'merge')
        }
      }
      @{
        type       = 'required_status_checks'
        parameters = @{
          strict_required_status_checks_policy = $true
          do_not_enforce_on_create             = $false
          required_status_checks               = $checks
        }
      }
    )
  }

  return @{
    name        = $Name
    target      = 'branch'
    enforcement = 'active'
    conditions  = @{
      ref_name = @{ include = @("refs/heads/$Branch"); exclude = @() }
    }
    rules       = $rules
  }
}

function Invoke-Gh {
  param([string[]]$Arguments, [string]$Body)

  if ($Body) {
    $tmp = [System.IO.Path]::GetTempFileName()
    [System.IO.File]::WriteAllText($tmp, $Body, (New-Object System.Text.UTF8Encoding($false)))
    try { return & gh @Arguments --input $tmp 2>&1 } finally { Remove-Item $tmp -Force }
  }
  return & gh @Arguments 2>&1
}

$existing = $null
try {
  $existing = Invoke-Gh @('api', "repos/$Repo/rulesets") | ConvertFrom-Json
} catch {
  $existing = @()
}

foreach ($target in @(
    @{ Name = 'neume-develop-protection'; Branch = 'develop' },
    @{ Name = 'neume-main-protection';    Branch = 'main' }
  )) {

  $body = (New-RuleSetBody -Name $target.Name -Branch $target.Branch) | ConvertTo-Json -Depth 12 -Compress
  $hit = $existing | Where-Object { $_.name -eq $target.Name } | Select-Object -First 1

  if ($hit) {
    $url = "repos/$Repo/rulesets/$($hit.id)"
    $out = Invoke-Gh @('api', '--method', 'PUT', $url) -Body $body
    Write-Host "[update] $($target.Name) -> $($target.Branch)"
  } else {
    $url = "repos/$Repo/rulesets"
    $out = Invoke-Gh @('api', '--method', 'POST', $url) -Body $body
    Write-Host "[create] $($target.Name) -> $($target.Branch)"
  }

  if ($out -match 'Upgrade to GitHub Pro|make this repository public') {
    Write-Host ''
    Write-Host '  服务端分支保护不可用：仓库为私有，且组织是 GitHub Free 计划。' -ForegroundColor Yellow
    Write-Host '  请先公开仓库，或把组织升级到 GitHub Team，然后重跑本脚本。' -ForegroundColor Yellow
    Write-Host '  在此之前请使用 pwsh scripts/install-hooks.ps1 的本地守卫。' -ForegroundColor Yellow
    exit 2
  }
  if ($out -match '"message"') { Write-Host $out -ForegroundColor Red; exit 1 }
}

Write-Host ''
Write-Host '当前 ruleset：' -ForegroundColor Cyan
& gh api "repos/$Repo/rulesets" --jq '.[] | "  \(.name)  [\(.target)]  \(.enforcement)"'
