# 贡献流程

> **组织约束豁免说明**：因本项目仍处于**试验性阶段**，不便采取 Harmonic-Loom 组织的严格分支保护约束（强制 PR 准入、禁止直推）。本仓库**允许直接 `push` 到 `develop` 与 `main`**；待项目进入稳定维护期后，再按需恢复组织统一规则。

## 分支模型（当前试验期）

```
dev/<topic> 或 fix/<topic>   ← 可选工作分支（大改动推荐）
        │  PR 或直接合并
        ▼
    develop                  ← 集成分支，允许直接 push
        │  PR 或直接推送
        ▼
      main                   ← 主分支，允许直接 push；可打版本 tag
        │  tag
        ▼
 v<major>.<minor>.<patch>[-branch]
```

| 分支 | 谁能推送 | 规则 |
| --- | --- | --- |
| `dev/*`、`fix/*` | 作者 | 自由推送，可 force-push 自己的分支 |
| `develop` | 维护者 / 协作者 | **允许直接 push**（试验期豁免 Harmonic-Loom 禁止直推约束）；建议本地先过验证 |
| `main` | 维护者 / 协作者 | **允许直接 push**（试验期豁免 Harmonic-Loom 禁止直推与仅限 `develop` PR 约束）；建议本地先过验证 |

## 日常流程

小步试验性改动可直接提交并推送到 `develop` 或 `main`：

```powershell
# 1. 本地验证（见下）
lake build
lake exe neume_core

# 2. 直接推送（允许 push 到 develop 或 main）
git push origin develop
# 或
git push origin main
```

对于较大或需要评审的改动，仍可使用特性分支 + PR：

```powershell
git switch -c dev/my-topic
lake build
lake exe neume_core
git push -u origin dev/my-topic
gh pr create --base develop --fill
```

## 发布流程

```powershell
# 可通过 PR 或直接推送更新 main，并在 main 上打 tag
git switch main
git pull --ff-only
git tag -a v0.1.0-alpha -m "NeumeCore v0.1.0-alpha"
git push origin v0.1.0-alpha
gh release create v0.1.0-alpha --notes-file docs/RELEASE-v0.1.0-alpha.md
```

Tag 格式建议为 `v<major>.<minor>.<patch>[-label]`，例如 `v0.1.0`、`v0.1.0-alpha`、`v0.2.0-beta`。

## 本地验证门禁

虽然放开了分支推送约束，代码与证明的**内核底线不变**。推送前请确保：

```powershell
lake build                 # 0 warning
lake exe neume_core        # 全部检查通过（条数见 README.md）
```

CI（`.github/workflows/ci.yml`）会在每次 `push` / `pull_request` 到 `develop` 或 `main` 时重复这两步，并拒绝 `sorry` / `admit` / 自定义 `axiom`。

## 分支保护的现状

- 当前远程仓库（`Harmonic-Loom/NeumeCore`）为**私有仓库**，且因项目具有试验性，**不采取 Harmonic-Loom 组织禁止直推 `develop` / `main` 的约束**。
- 本地钩子 `scripts/hooks/pre-push` 已放行 `develop` 与 `main` 的直接推送；`.github/workflows/policy.yml` 亦已将来源分支检查降级为提示（非阻断）。
- 服务端 ruleset 脚本 `scripts/setup-branch-protection.ps1` 现默认**不启用**强制 PR 准入（仅保护防误删与防强推，允许直接 push）；仅在未来项目退出试验期且显式传入 `-EnforceOrgPolicy` 时才按 Harmonic-Loom 组织规范恢复 PR 拦截。
