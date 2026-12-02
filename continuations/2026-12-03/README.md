# K₁₂₄(ℤ) · 2026-12-03 续证快照

**原命题 Subsingleton K124.IntegerK124 仍未通过无条件 Lean 验收。** 此快照接续 v0.1.0，保存分圆域与整覆盖、异常权重类群及原 Quillen 秩过滤的新增证明。各工具链分别核验；同名数学对象跨版本时仍需在同一环境中接线。

| Lean | 已经核验的结论 | 主要入口 |
| --- | --- | --- |
| 4.36.0 | 对每个奇素数，原分圆域的 étale Brauer 类由导子外各完备域的实际拉回检测。 | OriginalFieldDetection436 |
| 4.36.0 | 对有限剩余域的 henselian 局部环及可逆正整数 n，实际根单位层的 H² 消失。原整分圆覆盖上的 p 挠 Brauer 类沿具名数域泛点映射拉回为零。 | HenselianRootsVanishing、OriginalGenericPoint436 |
| 4.34.0-rc2 | 不动域类数与 p 互素可消去原类群的权重 −62 分量。587、607 的上游类数已用于实际域单射。 | Weight63ClassEndpoint、ExceptionalEtaleSupport |
| 4.34.0-rc2 | 对 311 的实际五次不动域，五个整高斯周期构成有理基；乘法表与 102 个范数证书给出真实整数环范数。Minkowski 界的整数部分至多为 3714。 | Weight63Discriminant、Cyclotomic311Norms、Cyclotomic311Minkowski |
| 4.34.1 | 原秩过滤的附着类空间与有理建筑双锥同伦等价，沿超平面降秩的相对面、带符号边界及逐度归一化相对链群均有具名证明。 | QuillenBuildingAttachment、BuildingRelativeBoundary、NormalizedRelativeCells |
| 4.33.1 | 原受限 Galois H² 在所有小于 100 的奇素数处消失，另保存了 Eisenstein 局部谱和整格结果。 | RationalH2Below100 及分支回执 |

**311 的状态。** 独立的整数范数见证和 PARI 完整认证给出的五次域类数为 1。九个 311 分支模块已通过 Lean 核验。最后的有限素数覆盖检查在 3520 ≤ l < 3552 的分段触及内核内存限额；预期名单只有 3547。依赖这一步的完整 Lean 类数声明和 311 专用 K124 端点尚未生成。101、103 的循环差分证书也只计作整数计算。

**其余缺口。** 泛点像为零已证明；从中推出整覆盖上的类为零仍需要同一工具链的泛点单射。NYLL 的 Dedekind 环闭点除子层与泛点单位商是当前入口。原 Quillen 群还需有限生成、124 度无 2 挠、奇素数的实际 Quillen–étale 比较单射，以及剩余异常权重的消失。秩过滤的下一步是把已验证的逐度分解与边界组装成增广链复形同构。

## 阅读与复算

- [模块核验记录](evidence/modules.json) 给出对应源文件、.olean 指纹及具名声明的传递公理。只有成功导出的模块进入这张表。较早的 4.33.1 受限 Galois 计算、谱计算和秩过滤另有[受限 Galois 回执](evidence/restricted-galois.json)、[谱回执](evidence/spectral.json)和[秩过滤回执](evidence/rank-filtration.json)。
- [待接通的源码](pending/)与[失败或未编译状态](evidence/pending.json)单列。ConstantFieldGerms 的修订使用了提升宇宙的整数常值层，修订本身尚未编译。
- [来源索引](sources.json) 逐工具链列出项目模块与导入关系。与 v0.1.0 或另一层字节相同的文件复用仓库已有路径。外部库按[固定提交](upstream.json)取得，[外部导入表](external-imports.json)记录所需名字。兼容层的可用变换在 [recipes](recipes/) 中；保留各上游项目自身的许可与署名。对于没有明确再分发许可的依赖，使用原仓库及有哈希约束的抽取指令。
- 准备对应 Lean/mathlib 版本与外部依赖后，可运行下列命令恢复带哈希校验的项目源，随后在该版本的依赖环境中按导入顺序使用 Lean。输出目录应单独为每个版本建立。发布时核对的是远端既有编译回执、发布源与数字证书；没有对公共快照另行执行全量干净构建。

~~~sh
python3 materialize.py 4.36.0 build/lean436 --upstreams /path/to/checkouts --overlays
python3 certificates/311/verify-quintic.py
~~~

第二条使用 Python 和 SymPy，只按整数与有理数检验 311 的高斯周期与 102 个范数见证。可选的 PARI 检查位于 [quintic311.gp](certificates/311/quintic311.gp)。
