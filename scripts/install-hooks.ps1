# 安装仓库本地 Git 钩子（pre-push 分支守卫）。
# 用法：pwsh scripts/install-hooks.ps1

$ErrorActionPreference = 'Stop'
$root = git rev-parse --show-toplevel
if (-not $root) { throw '不在 git 仓库内。' }

git -C $root config core.hooksPath scripts/hooks

Write-Host "已设置 core.hooksPath = scripts/hooks"
Write-Host "受保护分支：develop、main（直接 push 将被本地拒绝）"
Write-Host ""
Write-Host "验证：" -ForegroundColor Cyan
Write-Host "  git push origin develop   # 应当被拒绝"
Write-Host "  git push origin dev/x     # 应当成功"
