# 贡献流程（Harmonic-Loom 组织规范）

本仓库遵循 Harmonic-Loom 的统一分支模型。**`develop` 与 `main` 不接受直接 push**，所有变更必须经 PR 进入。

## 分支模型

```
dev/<topic> 或 fix/<topic>   ← 唯一的日常改动入口
        │  PR
        ▼
    develop                  ← 集成分支，必须 CI 全绿
        │  PR（唯一入口）
        ▼
      main                   ← 发布分支，只接受来自 develop 的 PR
        │  tag
        ▼
 v<major>.<minor>.<patch>[-branch]
```

| 分支 | 谁能推送 | 规则 |
| --- | --- | --- |
| `dev/*`、`fix/*` | 作者 | 自由推送，可 force-push 自己的分支 |
| `develop` | 仅 PR | 禁止直推、禁止删除、禁止强推；CI 必过 |
| `main` | 仅 PR（来源必须是 `develop`） | 禁止直推、禁止删除、禁止强推；CI 必过；唯一可打 tag 的分支 |

## 日常流程

```powershell
# 1. 从最新 develop 拉出工作分支
git switch develop
git pull --ff-only
git switch -c dev/my-topic

# 2. 改动 + 本地验证（见下）
lake build
lake exe neume_core

# 3. 推分支并开 PR 到 develop
git push -u origin dev/my-topic
gh pr create --base develop --fill

# 4. 合并后清理
git switch develop
git pull --ff-only
git branch -d dev/my-topic
```

## 发布流程

```powershell
# develop → main（main 只能通过这条路径更新）
gh pr create --base main --head develop --title "release: v0.1.0-alpha" --fill
# 合并后打 tag（tag 只允许在 main 上创建）
git switch main
git pull --ff-only
git tag -a v0.1.0-alpha -m "NeumeCore v0.1.0-alpha"
git push origin v0.1.0-alpha
gh release create v0.1.0-alpha --notes-file docs/RELEASE-v0.1.0-alpha.md
```

Tag 格式严格为 `vmajor.minor.patch[-branch]`，例如 `v0.1.0`、`v0.1.0-alpha`、`v0.2.0-beta`。

## 本地验证门禁

任何 PR 必须满足：

```powershell
lake build                 # 0 warning
lake exe neume_core        # 全部检查通过（条数见 README.md）
```

CI（`.github/workflows/ci.yml`）会重复这两步，并额外拒绝 `sorry` / `admit` / 自定义 `axiom`。

## 分支保护的现状与启用方式

> **重要**：GitHub 的 branch protection / rulesets 需要 **GitHub Pro/Team**（私有仓库）或**公开仓库**（Free 即可）。
> 本组织当前为 **Free 计划 + 私有仓库**，因此服务端保护**暂时无法开启**（GitHub API 返回 403）。

在转为公开仓库或升级到 Team 计划之前，用三层"软保护"补位：

1. **本地 pre-push 钩子**（防手滑直推）：

   ```powershell
   pwsh scripts/install-hooks.ps1
   ```

   安装后，任何指向 `develop` / `main` 的直接 push 都会被本地拒绝。

2. **PR 模板纪律**：合并前自查 `.github/pull_request_template.md` 的验证清单。

3. **CI 必过**：即使是私有仓库，PR 上的 red CI 也足以阻止误合并。

一旦仓库转为公开（或升级 Team），执行一次即可开启服务端强制：

```powershell
pwsh scripts/setup-branch-protection.ps1
```

该脚本为 `develop` 与 `main` 分别创建 ruleset（禁止删除、禁止强推、必须 PR、必须 CI 通过），并校验结果。脚本可重复执行（幂等更新）。
