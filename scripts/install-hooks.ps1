# 安装仓库本地 Git 钩子（pre-push 提示脚本）。
# 说明：因项目处于试验性阶段，不便采取 Harmonic-Loom 组织的禁止直推约束，
#       当前钩子允许直接推送 develop 与 main，仅在推送时输出提示。
# 用法：pwsh scripts/install-hooks.ps1

$ErrorActionPreference = 'Stop'
$root = git rev-parse --show-toplevel
if (-not $root) { throw '不在 git 仓库内。' }

git -C $root config core.hooksPath scripts/hooks

Write-Host "已设置 core.hooksPath = scripts/hooks"
Write-Host "当前策略：允许直接 push 到 develop 与 main（项目试验期豁免 Harmonic-Loom 约束）"
Write-Host ""
Write-Host "验证：" -ForegroundColor Cyan
Write-Host "  git push origin develop   # 允许直接推送"
Write-Host "  git push origin main      # 允许直接推送"
