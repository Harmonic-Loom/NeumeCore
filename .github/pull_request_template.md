## 变更内容

<!-- 这个 PR 做了什么，对应哪个语义层 / 哪条不变量。 -->

## 影响面

- [ ] 只涉及文档
- [ ] 涉及定义（`NeumeCore/*.lean` 的 `def`/`structure`/`inductive`）
- [ ] 涉及定理（`*Laws.lean`）
- [ ] 涉及可执行检查（`*Checks.lean` / `Main.lean`）

## 验证

- [ ] `lake build` 通过且无新增 warning
- [ ] `lake exe neume_core` 全绿，检查条数已同步更新到 `README.md`
- [ ] 无 `sorry` / `admit` / 自定义 `axiom`
- [ ] 若语义有变：`README.md` 的不变量清单与 `docs/ARTICLE.md` 的统计数字已同步

## 破坏性变更

<!-- 是否改变已发布语义？是则说明迁移方式，并确认需要 minor/major 版本号变更。 -->
