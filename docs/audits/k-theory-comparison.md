# Quillen K_n(ℤ) 在 n ≡ 4 (mod 8) 时的素数约化：文献与证明审计

审计日期：2026-11-28。对象均为 Quillen 代数 K 群；除特别声明外，不讨论负 K 群。

## 0. 最终结论

令

\[
k\ge 0,\qquad n=8k+4,\qquad m=4k+2,\qquad i=m+1=4k+3,
\qquad U_\ell=\operatorname{Spec}\mathbb Z[1/\ell].
\]

以下结论**无条件成立**：

\[
\boxed{K_{8k+4}(\mathbb Z)\{2\}=0.}
\tag{A}
\]

对每个奇素数 \(\ell\)，有比较同构

\[
\boxed{
K_{8k+4}(\mathbb Z)\{\ell\}
\simeq H^2_{\mathrm{cont}}(U_\ell,\mathbb Z_\ell(4k+3)).
}
\tag{B}
\]

这里 \(A\{\ell\}\) 表示阿贝尔群的 \(\ell\)-主扭子群；右端为连续 étale 上同调，而不是未经说明的离散系数上同调。由此得到精确的零检测判据：

\[
\boxed{
\begin{aligned}
K_{8k+4}(\mathbb Z)=0
&\iff \text{对每个奇素数 }\ell,
 H^2_{\mathrm{cont}}(U_\ell,\mathbb Z_\ell(i))=0\\
&\iff \text{对每个奇素数 }\ell,
 H^2_{\mathrm{et}}(U_\ell,\mathbb F_\ell(i))=0.
\end{aligned}}
\tag{C}
\]

还可把每个奇素数的判据变成圆分域理想类群的计算。令

\[
A_\ell=\operatorname{Cl}(\mathbb Q(\zeta_\ell))\{\ell\},
\quad \Delta_\ell=\operatorname{Gal}(\mathbb Q(\zeta_\ell)/\mathbb Q),
\quad \omega:\Delta_\ell\longrightarrow\mathbb Z_\ell^\times
\]

为 Teichmüller 特征。则

\[
\boxed{
K_{8k+4}(\mathbb Z)=0
\iff \text{对每个奇素数 }\ell,
A_\ell^{[\omega^{-(4k+2)}]}=0.
}
\tag{D}
\]

上标表示相应幂等元的像，指数按 \(\ell-1\) 取模。这里是 **零性等价**；并未断言整群 \(K_n(\mathbb Z)\{\ell\}\) 与该整系数类群特征分量自然同构。判据的模 \(\ell\) 版本来自 Kummer 序列和下降，随后用有限模的 Nakayama 引理。

**审计判断：2-主部分在整个同余类中已经解决，不是待补的猜想。剩余任务是奇素数的上述算术群计算。本文并未把“约化成立”误写成“所有奇素数部分都已消失”。** 核心依据为 [QFG]、[B]、[DF]、[N]、[RW]、[BKO]、[Ku]；逐步依赖见下文。

---

## 1. 符号与索引对照

| 对象 | 本文约定 | 容易发生的混淆 |
|---|---|---|
| K 群次数 | \(n=8k+4=2m=2i-2\) | 不应把权误写成 \(n/2\) |
| 非零候选的上同调次数、权 | \(H^2(-,\mathbb Z_\ell(i))\)，\(i=4k+3\) | 权是 \(n/2+1\) |
| 同一对角线另一个候选项 | \(H^0(-,\mathbb Z_\ell(m))\) | 它在整 \(\ell\)-进系数下消失，模 \(\ell\) 下不总消失 |
| Nickel 定理的指标 | 其 \((r,j)=(4k+3,2)\)，\(K_{2r-j}\) | 原文把上同调次数写作 \(i\)，本文为避免冲突改写成 \(j\) |
| Dwyer–Friedlander 谱序列 | \(E_2^{a,-b}=H^a(-,\mathbb Z_\ell(b/2))\Rightarrow K^{\mathrm{et}}_{b-a}\) | \(b\) 为偶数；本题 \((a,b)=(2,8k+6)\) |
| \(K_n(R)^\wedge_\ell\) | 群的完成 \(\varprojlim_rK_n(R)/\ell^r\) | 与完成谱的同伦群相等需要核查有限生成及逆极限 |
| \(K(R)^\wedge_\ell\) | 完成谱 \(\operatorname{holim}_rK(R;\mathbb Z/\ell^r)\) | 不宜对任意谱无条件交换 \(\pi_n\) 与 \(\operatorname{holim}\) |
| \(K_n(R;\mathbb Z/\ell^r)\) | Moore 系数 K 群 | 通常不是 \(K_n(R)/\ell^r\) |
| \(U_\ell\) | \(\operatorname{Spec}\mathbb Z[1/\ell]\) | 不是 \(\operatorname{Spec}\mathbb Z\)、\(\operatorname{Spec}\mathbb Z_{(\ell)}\) 或 \(\operatorname{Spec}\mathbb Z_\ell\) |
| \(\mathbb Z_\ell(i)\) | 逆系统 \((\mu_{\ell^r}^{\otimes i})_r\) 对应的连续系数 | 不是把普通离散常值层 \(\mathbb Z_\ell\) 直接代入 |

本题全部权 \(i\ge3\)，全部次数 \(n\ge4\)，因此避开比较定理低次数边界。

## 2. 短引理清单：从整 K 群到奇素数上同调

### 引理 L1：有限生成与秩零确实给出有限性

**假设。** \(n=8k+4>0\)。

**结论。** \(K_n(\mathbb Z)\) 是有限阿贝尔群。

**证明与依赖。** Quillen 的原始有限生成定理 [QFG, Theorem 1, p.179] 给出数域整数环全部 \(K_j\) 的有限生成。Borel [B, Proposition 12.2, p.271] 的秩公式对 \(j\ge2\)、按 \(j\bmod4\) 给出 \(0,r_1+r_2,0,r_2\)。取 \(F=\mathbb Q\)，偶数次数秩为零。有限生成阿贝尔群结构定理遂给出有限性。

**边界。** “有理化为零”单独只给出扭性，不给出有限性；\(\mathbb Q/\mathbb Z\) 即反例。有限生成是不可省略的输入。对 \(\mathbb Z[1/\ell]\) 的有限生成可由同一定位序列和有限域计算推出，不必归入 Borel 的原始结论。

### 引理 L2：定位只需消去右侧的 \(\ell\)-主部分

**假设。** \(n=2m>0\)，\(\ell\) 为任意素数。

**结论。**

\[
K_n(\mathbb Z)\otimes\mathbb Z_\ell
\xrightarrow{\sim}
K_n(\mathbb Z[1/\ell])\otimes\mathbb Z_\ell.
\tag{2.1}
\]

**证明。** Quillen 定位序列（亦见 [QFG, Remarks (2), pp.179–180]）的相关片段是

\[
K_{2m}(\mathbb F_\ell)\longrightarrow K_{2m}(\mathbb Z)
\longrightarrow K_{2m}(\mathbb Z[1/\ell])
\longrightarrow K_{2m-1}(\mathbb F_\ell).
\tag{2.2}
\]

有限域计算 [QFF, Theorem 8] 为

\[
K_{2m}(\mathbb F_q)=0,\qquad
K_{2m-1}(\mathbb F_q)\simeq\mathbb Z/(q^m-1)\quad(m\ge1).
\tag{2.3}
\]

因此左端**整系数下已经为零**；右端通常非零，但 \(\ell\nmid\ell^m-1\)，故张量 \(\mathbb Z_\ell\) 后为零。\(\mathbb Z_\ell\) 是平坦 \(\mathbb Z\)-模，故得 (2.1)。本论证不需要定位边界映射满射，也不声称中间两个整 K 群同构。

**系数补充。** 用有限系数通用系数序列，还可得 \(n>1\) 时两环的 \(\mathbb Z/\ell^r\)-系数 K 群同构；参见 [DF, Proposition 8.1, pp.273–274]。不可把这说成所有次数的完成谱等价，因为 \(K_0(\mathbb F_\ell)=\mathbb Z\) 不会在 \(\ell\)-完成后消失。

**概形区别。** 标准 étale Tate 扭 \(\mu_{\ell^r}^{\otimes i}\) 要在 \(\ell\) 可逆的 \(U_\ell\) 上使用。先以 (2.1) 转到 \(U_\ell\)，再做比较；不能把 \(\operatorname{Spec}\mathbb Z\) 的闭点 \(\ell\) 默默删掉。

### 引理 L3：本题中群完成与谱完成相容

**假设。** \(R=\mathbb Z\) 或 \(\mathbb Z[1/\ell]\)，考虑本题的正次数。

**结论。**

\[
\pi_n(K(R)^\wedge_\ell)
\simeq K_n(R)^\wedge_\ell
\simeq K_n(R)\otimes\mathbb Z_\ell.
\tag{2.4}
\]

若 \(K_n(R)\) 有限，则这些群又等于 \(K_n(R)\{\ell\}\)。

**证明。** 有通用系数短正合列

\[
0\to K_n(R)/\ell^r
\to K_n(R;\mathbb Z/\ell^r)
\to K_{n-1}(R)[\ell^r]\to0.
\tag{2.5}
\]

在系数约化 \(r+1\to r\) 下，最右侧的转换映射是乘 \(\ell\)，不是把扭子群作为集合包含。有限生成使其扭子部分指数有界，故该塔的逆极限为零。各有限系数 K 群有限，因而满足 Mittag–Leffler 条件；Milnor 序列中的 \(\varprojlim^1\) 也为零。最后使用有限生成模的完成等于张量 \(\mathbb Z_\ell\)。这是本题环境下的证明，不是任意 K 谱的无条件恒等式。

**依赖。** L1 的有限生成输入、L2 的定位；通用系数及逆极限形式同 [DF, Proposition 5.1 及 Theorem 8.7 的证明]。

### 引理 L4：奇素数的精确 Quillen–Lichtenbaum 接口

**假设。** \(\ell\ne2\)，\(R=\mathbb Z[1/\ell]\)，\(r>1\)，\(j\in\{1,2\}\)。

**结论。** 已证明的 Quillen–Lichtenbaum 比较给出

\[
K_{2r-j}(R)\otimes\mathbb Z_\ell
\xrightarrow{\sim}
H^j_{\mathrm{cont}}(\operatorname{Spec}R,\mathbb Z_\ell(r)).
\tag{2.6}
\]

本题取 \((r,j)=(4k+3,2)\)。[N, §3.4, Theorem 3.2 及其前的显示式] 正是这个指标和范围的已发表表述。

**证明接口。** 原始 étale K 理论谱序列来自 [DF, Propositions 5.1–5.2, pp.260–261]；代数 K 理论到 étale K 理论的比较同构使用已证明的 Quillen–Lichtenbaum／范剩余定理链条，[N, Theorem 3.2] 明示其依赖，[WNR] 说明证明链条的完成。下两条引理把 étale K 群到 \(H^2\) 的步骤展开，避免仅用定理名称掩盖索引。

**历史警告。** [DF, Theorem 8.7, p.276] 当时只给出有关映射的满射，不能把它单独引用为今天的同构定理；其 Remark 8.8 清楚保留了当时的比较问题。[Ku, Proposition 2.1, p.227] 也不能单独补足现代同构。本文使用比较映射及谱序列边缘映射，不以未注明正规化的高阶整 Chern 类替代它；不同 Chern 类约定可能带来阶乘因子。

### 引理 L5：奇素数谱序列恰好留下权 \(i=m+1\) 的 \(H^2\)

**假设。** \(\ell\) 奇，\(n=2m\ge4\)。

**结论。**

\[
K^{\mathrm{et}}_{2m}(U_\ell;\mathbb Z_\ell)
\simeq H^2_{\mathrm{cont}}(U_\ell,\mathbb Z_\ell(m+1)).
\tag{2.7}
\]

**证明。** 用 [DF, Proposition 5.1] 的指标，写成

\[
E_2^{a,-b}=H^a_{\mathrm{cont}}(U_\ell,\mathbb Z_\ell(b/2))
\Longrightarrow K^{\mathrm{et}}_{b-a}(U_\ell;\mathbb Z_\ell),
\tag{2.8}
\]

其中 \(b\) 为非负偶数，奇数行项为零。奇素数下 \(\operatorname{cd}_\ell(U_\ell)\le2\)，相关有限系数上同调群有限；这些算术输入见 [DF, §8, p.273]。实处的分解群是阶为 2 的群，其奇素数系数高次上同调为零，不造成这里的额外列。

总次数 \(b-a=2m\) 只可能有

\[
(a,b)=(0,2m),\quad (2,2m+2),
\]

分别为 \(H^0(U_\ell,\mathbb Z_\ell(m))\) 与 \(H^2(U_\ell,\mathbb Z_\ell(m+1))\)。第一个为零：圆分特征 \(\chi_\ell\) 在 \(G_{\mathbb Q,\{\ell,\infty\}}\) 上有无限像，而 \(m>0\)；某个群元素的 \(\chi_\ell^m-1\ne0\)，在无扭模 \(\mathbb Z_\ell\) 上只能消去零不变量。

所有 \(d_2\) 都进入或来自零的奇数行，\(d_r\)（\(r\ge3\)）超出 \(0\le a\le2\)。因此没有相关微分，也没有两个非零分次之间的扩张问题，得到 (2.7)。结合 L2–L4 即为 (B)。

### 引理 L6：连续上同调的逆极限与模 \(\ell\) 零检测

**假设。** \(\ell\) 奇，\(i=4k+3\)。

**结论。**

\[
\begin{aligned}
H^2_{\mathrm{cont}}(U_\ell,\mathbb Z_\ell(i))
&\simeq\varprojlim_rH^2_{\mathrm{et}}(U_\ell,\mu_{\ell^r}^{\otimes i}),\\
H^2_{\mathrm{cont}}(U_\ell,\mathbb Z_\ell(i))/\ell
&\simeq H^2_{\mathrm{et}}(U_\ell,\mathbb F_\ell(i)).
\end{aligned}
\tag{2.9}
\]

而且整 \(\ell\)-进群为零，当且仅当模 \(\ell\) 群为零。

**证明。** 采用

\[
R\Gamma_{\mathrm{cont}}(U_\ell,\mathbb Z_\ell(i))
=R\varprojlim_rR\Gamma_{\mathrm{et}}(U_\ell,\mu_{\ell^r}^{\otimes i}).
\]

Jannsen [J, (0.2), p.208] 给出

\[
0\to\varprojlim{}^1 H^{q-1}_{\mathrm{et}}(U_\ell,\mu_{\ell^r}^{\otimes i})
\to H^q_{\mathrm{cont}}(U_\ell,\mathbb Z_\ell(i))
\to\varprojlim H^q_{\mathrm{et}}(U_\ell,\mu_{\ell^r}^{\otimes i})\to0.
\tag{2.10}
\]

有限系数上同调的有限性使这些塔满足 Mittag–Leffler 条件，所以 \(\varprojlim^1=0\)。由奇素数的上同调维数界还得到 \(H^3_{\mathrm{cont}}=0\)。对乘 \(\ell\) 的短正合列应用 Bockstein，遂有 (2.9)。由 (B) 及 L1，左侧整系数群是有限 \(\ell\)-群；有限群的 Nakayama 引理完成零检测。[Ku, Corollary 1.5, p.226] 亦明确使用相同的 \(H^3=0\) 与模素数判据。

**不能省略的区别。** 这并不是声称
\(K_{2m}(U_\ell;\mathbb F_\ell)=K_{2m}(U_\ell)/\ell\)。实际上，有限系数谱序列在本范围给出

\[
0\to H^2(U_\ell,\mathbb F_\ell(m+1))
\to K_{2m}(U_\ell;\mathbb F_\ell)
\to H^0(U_\ell,\mathbb F_\ell(m))\to0.
\tag{2.11}
\]

当 \(\ell-1\mid m\) 时，最后一项不为零；例如本题所有 \(m=4k+2\) 对 \(\ell=3\) 都满足这一条件。它与 (2.5) 的相邻次数扭子项相容，不反驳 (B)。因此不能用“有限系数 K 群为零”替换本题所需的判据。

### 引理 L7：奇素数判据可化为明确的圆分类群特征分量

**假设。** \(\ell\) 奇，\(i=4k+3\)，采用第 0 节的 \(A_\ell,\Delta_\ell,\omega\)。

**结论。**

\[
H^2_{\mathrm{et}}(U_\ell,\mathbb F_\ell(i))=0
\iff A_\ell^{[\omega^{1-i}]}=0.
\tag{2.12}
\]

**证明。** 令 \(V_\ell=\operatorname{Spec}\mathbb Z[\zeta_\ell,1/\ell]\)。这是 \(U_\ell\) 上群为 \(\Delta_\ell\) 的有限 étale 覆盖，群阶 \(\ell-1\) 对 \(\ell\)-系数可逆。Kummer 序列和下降给出

\[
H^2(U_\ell,\mathbb F_\ell(i))
\simeq
\left(\operatorname{Cl}(\mathbb Q(\zeta_\ell))/\ell
\otimes_{\mathbb F_\ell}\mathbb F_\ell(i-1)\right)^{\Delta_\ell}.
\tag{2.13}
\]

这里需要两个实际算术事实，而非仅形式化改写：圆分域只有一个在 \(\ell\) 上的素点，且该素理想由 \(1-\zeta_\ell\) 生成，因此倒置它不改变类群；该域全虚，删去这个唯一有限素点后，Brauer 群由局部不变量总和为零而消失。于是 Kummer 序列没有遗留的 Brauer 项。

扭 \(i-1\) 的特征是 \(\omega^{i-1}\)，取不变量选中类群的 \(\omega^{1-i}\) 特征分量。选择扭模的基后得到通常的特征空间写法；其零性不依赖此选择。再用 \(A_\ell\) 有限及 Nakayama 引理，得到 (2.12)。

**依赖与索引。** [Ku, Lemma 1.2、公式 (1), p.224；下降步骤 p.225；Corollary 1.5, p.226]。该文的权 \(r\) 对应本文 \(i\)，其类群特征指数 \(1-r\) 对应 \(-(4k+2)\)，不是 \(+(4k+3)\)。

由于指数 \(-(4k+2)\) 为偶数，这是一个“加号”特征部分。所有素数的 Vandiver 猜想成立将足以推出本题所有奇素数部分消失，但本文不把 Vandiver 当成已证输入，也不把此处所选的特征部分直接等同于整个 Vandiver 命题。

---

## 3. 2-主部分：无条件结论及两条可核查路线

### 引理 L8：Rognes–Weibel 的 2-秩定理直接给出消失

**假设。** \(k\ge0\)，\(R=\mathbb Z[1/2]\)。

**结论。** \(K_{8k+4}(R)\{2\}=0\)，因而 \(K_{8k+4}(\mathbb Z)\{2\}=0\)。

**证明。** [RW, Theorem 0.7, pp.4–5；正文 Theorem 7.11, pp.43–44] 对有实嵌入的数域及其 2-整数环给出：本同余类的 2-主 K 群的 2-秩是

\[
s+u-1,
\tag{3.1}
\]

其中 \(s\) 是 2 上素点数，\(u\) 是窄类群 \(\operatorname{Pic}^+(R)\) 的 2-秩。对 \(\mathbb Q\)，\(s=1\)，而 \(\operatorname{Pic}^+(\mathbb Z[1/2])=0\)：每个理想可取正生成元，单位 \(-1\) 提供需要的符号改变。因此 \(u=0\)。有限 2-群的 2-秩为零就意味着群为零，最后用 L2 转回 \(\mathbb Z\)。

**“窄”的意义。** \(\operatorname{Pic}^+\) 用全正主理想取商，不能一般地替换为普通 \(\operatorname{Pic}\)。本题只有一个实处，且符号映射满射，二者均为零。

**证明历史。** Weibel 1997 年短文 [W97] 的 Theorem 1／Table 1 已列出本同余类只有奇数阶部分；但不能只靠该公告略过证明依赖。[RW, p.5] 明确说明早期证明用了当时尚未验证的谱序列乘法兼容性假设，并说明由该文 Theorem 5.3（pp.24–28）的论证替换。故正确结论不是“1997 年的假设仍需补证”，也不是不注明这一历史问题；应引用 [RW] 的修复后证明。[BKO] 的后续比较定理提供另一可核查表述。

### 引理 L9：实拓扑比较在次数 \(8k+4\) 的显式计算

**假设。** 使用 \(\mathbb Q\) 的 2-完成 Bökstedt 同伦笛卡尔方块。

**结论。** 同样得到 \(K_{8k+4}(\mathbb Z[1/2])^\wedge_2=0\)。

**比较方块及出处。** 在正同伦次数可使用

```text
K(ℤ[1/2])^∧₂  ─────────→  ko^∧₂
       │                      │ c
       ↓                      ↓
  K(𝔽₃)^∧₂    ─────────→  ku^∧₂ .
```

这里 \(ko,ku\) 是连通实、复拓扑 K 理论，\(c\) 是复化。参见 [BKO, 作者版公式 (1), p.2；Theorem 1.2, p.4；Appendix A, Theorem A.1, pp.29–30]。作者的上标 \(c\) 表示连通覆盖、\(\#\) 表示 2-完成；本文右上方箭头的字母 \(c\) 则表示复化，不应混淆。

该定理要求全实域为 2-regular。对 \(\mathbb Q\)，[BKO, Proposition 2.1(4), 作者版 p.7] 的“唯一 2 上素点、窄类群阶为奇数”判据由上一引理的初等计算满足。取辅助有限域 \(\mathbb F_3\)。底边是 Brauer lifting 型映射，**不是不存在的环嵌入 \(\mathbb F_3\hookrightarrow\mathbb C\)**；[BKO, Appendix A] 以 3-进整数的刚性比较说明构造。[W97, Corollary 8, p.619] 的版本使用 \(K(\widehat{\mathbb Z}_3)\)，经刚性换成这里的 \(K(\mathbb F_3)\)。

**次数计算。** 令 \(n=8k+4\)。同伦纤维序列的长正合列给出

\[
\pi_{n+1}ku^\wedge_2\longrightarrow
\pi_nK(\mathbb Z[1/2])^\wedge_2\longrightarrow
\pi_nko^\wedge_2\oplus\pi_nK(\mathbb F_3)^\wedge_2
\longrightarrow\pi_nku^\wedge_2.
\tag{3.2}
\]

此处 \(\pi_{n+1}ku=0\)，有限域的偶数正次数 K 群为零，而 \(\pi_nko^\wedge_2=\pi_nku^\wedge_2=\mathbb Z_2\)。复化在次数 \(8k+4\) 是乘 \(2\)，因此 (3.2) 化成

\[
0\longrightarrow \pi_nK(\mathbb Z[1/2])^\wedge_2
\longrightarrow\mathbb Z_2\xrightarrow{\times2}\mathbb Z_2.
\tag{3.3}
\]

乘 2 **不是同构，但它是单射**，故所求 K 群为零。

为固定 Bott 索引，可取实类 \(x\in\pi_4ko\)、\(\beta_R\in\pi_8ko\) 以及复类 \(\beta_C\in\pi_2ku\)，则

\[
c(x)=2\beta_C^2,\qquad c(\beta_R)=\beta_C^4,
\qquad c(x\beta_R^k)=2\beta_C^{4k+2}.
\tag{3.4}
\]

这个明确的系数约定见 [LNS, Example 9.2；另见 §5、Remark 5.2]。本条不是在奇素数的三列 étale 谱序列中令 \(\ell=2\)，而是真正使用实拓扑比较。

### 引理 L10：普通 2-进 \(H^2\) 在本题也为零，但一般比较含实处修正

**假设。** \(F\) 有 \(r_1>0\) 个实嵌入，\(R\) 为其 2-整数环。令 \(t,u\) 为普通、窄类群的 2-秩，\(j=u-t\)。

**结论与出处。** [RW, Corollary 7.12(b), p.44] 给出

\[
0\to(\mathbb Z/2)^\rho\to K_{8k+4}(R)\{2\}
\to H^2_{\mathrm{cont}}(\operatorname{Spec}R,\mathbb Z_2(4k+3))\to0,
\qquad j\le\rho<r_1.
\tag{3.5}
\]

对 \(F=\mathbb Q\)，\(r_1=1\)、\(j=0\)，所以 \(\rho=0\)。再用 L8，得到

\[
H^2_{\mathrm{cont}}(U_2,\mathbb Z_2(4k+3))=0.
\tag{3.6}
\]

这解释了为何本题最后确实可写出普通 \(H^2\) 的同构；它**不是**任意实数域的未经修正的 2-进 Quillen–Lichtenbaum 断言。普通与窄类群的差、实处扩张项在一般域上不能删除。

### 引理 L11：实处、正上同调和 Tate 修正必须区分

**假设。** \(T=\mathbb Z_2(i)\)，\(i=4k+3\) 为奇数。

**局部计算。** 实处绝对 Galois 群为 \(C_2\)，复共轭在 \(T\) 上作用为 \(-1\)。循环群上同调直接给出

\[
H^0(\mathbb R,T)=0,\qquad
H^{2a+1}(\mathbb R,T)=\mathbb Z/2\ (a\ge0),\qquad
H^{2a}(\mathbb R,T)=0\ (a\ge1).
\tag{3.7}
\]

因此普通 2-上同调不能只保留次数 \(0,1,2\)；“虚上同调维数为 2”不能当成“普通 2-上同调维数为 2”。模 2 系数下，实处 \(H^q(C_2,\mathbb F_2)=\mathbb F_2\) 对所有 \(q\ge0\) 都非零。

**三种不同对象。**

1. 普通连续 étale 上同调 \(H^q_{\mathrm{cont}}(U_2,T)\)。
2. 实处限制的核
   \[
   \widetilde H^2(U_2,T)=\ker\left(H^2(U_2,T)\to\bigoplus_{v\text{ 实}}H^2(F_v,T)\right).
   \]
   这是 [RW, Definition 6.6] 所用的波浪号核约定。
3. 全正／正上同调，本文固定约定
   \[
   R\Gamma_+(U_2,T)=\operatorname{Cone}\left(
   R\Gamma(U_2,T)\to\bigoplus_{v\mid\infty}R\Gamma(F_v,T)\right)[-1].
   \tag{3.8}
   \]
   它对应 Kahn [K, §5, p.76] 的 \(H_+^q(F,A)=H^{q-1}(F,A_+)\)；整数环／有限分歧群的版本见 [M, §2.2, pp.677–678, Proposition 2.4]。若文献以 Tate 复形替换无穷处复形来定义修正紧支撑上同调，则又是另一种需明确声明的约定，不能仅因名字都带“修正”便混用。

由 (3.8) 有

\[
0\to\operatorname{coker}\left(H^1(U_2,T)\to\bigoplus_{v\mid\infty}H^1(F_v,T)\right)
\to H_+^2(U_2,T)\to\widetilde H^2(U_2,T)\to0.
\tag{3.9}
\]

所以正上同调一般不只是普通上同调限制映射的核。

**本题的额外核查。** 对 \(\mathbb Q\) 及奇数权，(3.7) 先给出 \(\widetilde H^2=H^2\)。还需证明 (3.9) 的余核为零：令 \(W=\mathbb Q_2(i)/\mathbb Z_2(i)\)。全局和实处的 \(H^0(W)\) 都为 \(\mathbb Z/2\)：复共轭排除更高阶不变量，而所有元素都固定阶 2 子群。实处 \(H^0(\mathbb R,\mathbb Q_2(i))=H^1(\mathbb R,\mathbb Q_2(i))=0\)。自然 Bockstein 因而把全局阶 2 不变量送到实处 \(H^1(\mathbb R,T)\) 的生成元。限制 \(H^1(U_2,T)\to H^1(\mathbb R,T)\) 满射，故

\[
H_+^2(U_2,T)=\widetilde H^2(U_2,T)=H^2(U_2,T)=0.
\tag{3.10}
\]

其中相等表示上述自然映射给出的同构。正群与普通群在本题这个次数恰好一致，是附加证明的结果，不是定义。

**模 2 的重要反例。** 尽管 (3.6) 为零，仍有

\[
H^2_{\mathrm{et}}(U_2,\mathbb F_2(i))\simeq\mathbb F_2\ne0.
\tag{3.11}
\]

模 2 扭为平凡扭；Kummer 序列中 \(\operatorname{Pic}(\mathbb Z[1/2])=0\)，而 Brauer 群的 2-扭部分由 2 处与实处各为 \(1/2\) 的局部不变量给出一个 \(\mathbb Z/2\)。同一计算见 [RW, Example 2.8；Proposition 6.13 的证明, p.35]。Bockstein 的 \(H^3_{\mathrm{cont}}\) 实处贡献在这里不为零，正是奇素数引理 L6 不能照搬到 2 的原因。

---

## 4. 有限阿贝尔群层面的总装接口

### 引理 L12：未来形式化只需一个有限群零检测接口

**假设。** \(A\) 为有限阿贝尔群。

**结论。** 下列命题等价：

\[
A=0;
\qquad \forall\ell\text{ 素数},\ A\{\ell\}=0;
\qquad \forall\ell\text{ 素数},\ A/\ell A=0;
\qquad \forall\ell\text{ 素数},\ A[\ell]=0.
\tag{4.1}
\]

**依赖。** 有限阿贝尔群的主分解，或有限群阶的素因子及 Cauchy 定理。若已给出 \(A\{2\}=0\)，只需检查奇素数。对有限 \(\ell\)-群 \(B\)，\(B/\ell B=0\Rightarrow B=0\)；也可由乘 \(\ell\) 满射、有限性及迭代直接证明。

可把未来 Lean 证明分成三个互不混淆的接口：有限群性；2-主消失；每个奇素数与算术群的比较同构。算术定理作为显式假设输入，最后的群论拼接不需形式化整个 étale 理论。\(A[\ell]\) 与 \(A/\ell A\) 的零性等价不意味着有一个不加选择的自然同构。

**计算范围。** 固定 \(n\) 时，有限性保证只有有限多个素数可能出现，但单凭“有限”并没有给出可执行的素数上界。若只计算某个有限素数集合，必须另给一个已认证的群阶／素因子支集上界，或对所有集合外素数给出统一消失论证。本文的约化本身不提供这种上界。

## 5. 关键审计表

| 待核说法 | 判断 | 正确替代 |
|---|---|---|
| Borel 的有理秩零自动意味着有限 | 不充分 | 加 Quillen 原始有限生成定理 |
| 定位两端的有限域 K 群都为零 | 错误 | 左端偶数群整系数为零；右端奇数群仅 \(\ell\)-主部分为零 |
| \(K_n(\mathbb Z)\cong K_n(\mathbb Z[1/\ell])\) | 本论证不支持 | 本题所需且已证的是张量 \(\mathbb Z_\ell\) 后同构 |
| \(K_n(-;\mathbb Z/\ell^r)=K_n(-)/\ell^r\) | 一般错误 | 保留相邻次数的 \(\ell^r\)-扭子项 |
| 本题对应权 \(n/2\) 的 \(H^2\) | 差一位 | 权为 \(n/2+1=4k+3\) |
| 有限系数谱序列只有 \(H^2\) | 错误 | 还可能有权 \(m\) 的 \(H^0\) |
| 普通 2-étale 上同调维数为 2 | 有实处时错误 | 使用实处修正或真正的实拓扑比较 |
| 1997 年公告足以忽略证明历史 | 不严谨 | 引 [RW] 对兼容性缺口的修复 |
| 本同余类 2-主消失仍取决于猜想 | 错误 | [RW]／[BKO] 给出无条件通用消失 |
| 复化在次数 \(8k+4\) 是同构 | 在 2-进系数下错误 | 它是乘 2；所需的是单射性 |
| \(H^2(U_2,\mathbb Z_2(i))=0\) 等价于模 2 的 \(H^2=0\) | 本题即有反例 | 保留 \(H^3\) 的 Bockstein 项 |
| “修正”“正”“核”上同调都是同一对象 | 一般错误 | 写出各自复形／核定义及连接序列 |
| 比较定理把所有奇素数计算自动完成 | 错误 | 它只把问题送到明确的上同调或类群特征部分 |
| 有限性自动给出待查素数的显式有限清单 | 错误 | 仍需支集上界或集合外统一证明 |

## 6. 原始文献及准确定位

下列页码默认指**印刷页码**；[BKO] 特别标为作者版页码。链接用于公开查阅，不代表向这些服务上传本文。

### [QFG] 有限生成的原始定理

Daniel Quillen, **Finite generation of the groups K_i of rings of algebraic integers**, in *Algebraic K-theory I: Higher K-theories*, Lecture Notes in Mathematics **341** (1973), **179–198**。

- 准确定位：**Theorem 1, p.179**；紧接的 Remarks，尤其 (2)，讨论定位及有限域结果。
- [原书扫描卷](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/bass-seattle.pdf)
- [DOI: 10.1007/BFb0067056](https://doi.org/10.1007/BFb0067056)
- 这是所需有限生成的原始来源，而非把有限生成误归给 Borel。

### [B] Borel 的有理秩

Armand Borel, **Stable real cohomology of arithmetic groups**, *Annales scientifiques de l’École Normale Supérieure*, série 4, **7** (1974), **235–272**。

- 准确定位：**Proposition 12.2, p.271**。
- [原论文 PDF，NUMDAM](https://www.numdam.org/item/10.24033/asens.1269.pdf)
- [DOI: 10.24033/asens.1269](https://doi.org/10.24033/asens.1269)

### [QFF] 有限域 K 群

Daniel Quillen, **On the cohomology and K-theory of the general linear groups over a finite field**, *Annals of Mathematics* **96** (1972), **552–586**。

- 准确定位：**Theorem 8**；该编号亦由 Quillen 本人的 [QFG, Remarks (2)] 交叉确认。
- [期刊原文页](https://annals.math.princeton.edu/1972/96-3/p07)
- [DOI: 10.2307/1970825](https://doi.org/10.2307/1970825)
- 访问限制：本次未取得此定理所在原页的图像，故不猜测其页码。有限域公式另由 [DF, §8、Proposition 8.1] 及 [N, §3.2, (3.3)] 交叉核验。

### [DF] 原始 étale K 理论谱序列和定位接口

William G. Dwyer and Eric M. Friedlander, **Algebraic and étale K-theory**, *Transactions of the American Mathematical Society* **292** (1985), **247–280**。

- **Proposition 5.1, p.260**：整 \(\ell\)-进／逆极限谱序列。
- **Proposition 5.2, pp.260–261**：有限系数谱序列。
- **§8, p.273**：奇素数上同调维数和数环背景。
- **Proposition 8.1, pp.273–274**：倒置 \(\ell\) 的有限系数比较。
- **Theorem 8.7、Remark 8.8, p.276**：当时证明的满射及尚待完成的比较，不可误引为全部现代同构。
- [作者上传全文](https://www.researchgate.net/publication/239378605_Algebraic_and_Etale_K-Theory)
- [DOI: 10.1090/S0002-9947-1985-0805962-2](https://doi.org/10.1090/S0002-9947-1985-0805962-2)

### [N] 已证明的奇素数 QL 接口的精确表述

Andreas Nickel, **On the p-adic Beilinson conjecture and the equivariant Tamagawa number conjecture**, *Selecta Mathematica* **28** (2022), article **3**（2021 年在线发表）。

- 准确定位：**§3.4, Theorem 3.2**，及定理之前的 \(ch^{(p)}_{r,j}\) 显示式；范围为奇素数、\(r>1\)、\(j=1,2\)。
- 有限域式另见 **§3.2, (3.3)**。
- [期刊全文／DOI: 10.1007/s00029-021-00717-3](https://link.springer.com/article/10.1007/s00029-021-00717-3)
- 它是研究论文中对现已证明比较定理的精确使用，不应把该定理的原创归属归给 Nickel。

### [WNR] 范剩余定理证明链条的完成

Charles Weibel, **The norm residue isomorphism theorem**, *Journal of Topology* **2** (2009), **346–372**。

- [DOI: 10.1112/jtopol/jtp013](https://doi.org/10.1112/jtopol/jtp013)
- 本审计用它说明 Rost–Voevodsky 证明链条的完成；本次仅核验公开摘要和 [N] 的明确依赖说明，不把未逐页复核的全文当成已重新验证的证明。

### [J] 连续 étale 上同调与逆极限

Uwe Jannsen, **Continuous étale cohomology**, *Mathematische Annalen* **280** (1988), **207–245**。

- 准确定位：**公式 (0.2), p.208**，含 \(\varprojlim^1\) 项的短正合列。
- [作者机构库 PDF](https://epub.uni-regensburg.de/26684/1/jannsen12.pdf)
- [DOI: 10.1007/BF01456052](https://doi.org/10.1007/BF01456052)

### [RW] 2-主部分的核心无条件来源

John Rognes and Charles Weibel, with an appendix by Manfred Kolster, **Two-primary algebraic K-theory of rings of integers in number fields**, *Journal of the American Mathematical Society* **13** (2000), **1–54**。

- **Theorem 0.7, pp.4–5；Theorem 7.11, pp.43–44**：本题所用 2-秩公式。
- **Corollary 7.12(b), p.44**：\(K_{8k+4}\) 与普通权 \(4k+3\) 的 \(H^2\) 之间的精确短正合列。
- **p.5**：早期证明的兼容性假设及修复说明；**Theorem 5.3, pp.24–28**：替代论证。
- **Definition 6.6**：实处限制核 \(\widetilde H\)；**Theorem 6.14(b), p.36**：实数域的整套比较。
- **Example 2.8；Proposition 6.13 的证明, p.35**：模 2 上同调和实处高次贡献。
- [作者 PDF](https://sites.math.rutgers.edu/~weibel/archive/papers-dir/RognesWeibel.pdf)
- [DOI: 10.1090/S0894-0347-99-00317-3](https://doi.org/10.1090/S0894-0347-99-00317-3)

### [W97] 较早的整数 K 群公告与方块

Charles Weibel, **The 2-torsion in the K-theory of the integers**, *Comptes Rendus de l’Académie des Sciences, Paris*, série I, **324** (1997), **615–620**。

- **Theorem 1, p.616；Table 1, p.617**：本同余类标为只有奇数阶部分。
- **Corollary 8, p.619**：使用 \(\widehat{\mathbb Z}_3\) 的实拓扑比较方块。
- [作者 PDF](https://sites.math.rutgers.edu/~weibel/archive/papers-dir/2torsion-KZ.pdf)
- 必须连同 [RW, p.5] 的历史修复说明阅读。

### [BKO] 实拓扑方块的后续原始研究证明

A. J. Berrick, Max Karoubi and Paul Arne Østvær, **Hermitian K-theory and 2-regularity for totally real number fields**, *Mathematische Annalen* **349** (2011), **117–159**。

- 以下为所链接 **2010 年作者版页码**，不是期刊页码：**公式 (1), p.2；Theorem 1.2, p.4；Proposition 2.1(4), p.7；Appendix A, Theorem A.1, pp.29–30**。
- [作者版 PDF](https://webusers.imj-prg.fr/~max.karoubi/Publications/85.pdf)
- [arXiv:0903.2545](https://arxiv.org/abs/0903.2545)

### [LNS] 实、复拓扑 K 理论复化的明确系数约定

Markus Land, Thomas Nikolaus and Marco Schlichting, **L-theory of C*-algebras**, *Proceedings of the London Mathematical Society* **127** (2023), **1451–1506**。

- 准确定位：**Example 9.2**；另见 **§5、Remark 5.2**。用于核对 \(c(x)=2\beta_C^2\)、\(c(\beta_R)=\beta_C^4\)。这是明确使用这些系数的研究论文，并非声称它是 Bott 周期性的最早出处。
- [期刊全文／DOI: 10.1112/plms.12564](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/plms.12564)

### [Ku] 圆分类群的精确特征分量

Masato Kurihara, **Some remarks on conjectures about cyclotomic fields and K-groups of Z**, *Compositio Mathematica* **81** (1992), **223–236**。

- **Lemma 1.2、公式 (1), p.224；下降 p.225；Corollary 1.5, p.226**。
- **Proposition 2.1, p.227** 为当时的比较结果，勿单独误引为现代 QL 同构。
- [原论文 PDF，NUMDAM](https://www.numdam.org/item/CM_1992__81_2_223_0.pdf)

### [K] 全正 Galois 上同调的原始定义

Bruno Kahn, **Descente galoisienne et K₂ des corps de nombres**, *K-Theory* **7** (1993), **55–100**。

- 准确定位：**§5, p.76**，\(A_+\)、\(H_+^q(F,A)=H^{q-1}(F,A_+)\) 的定义及实处长正合列；同页 **(5.1)、Propositions 5.1–5.2**。
- [作者提供的原文 PDF](https://webusers.imj-prg.fr/~bruno.kahn/preprints/descentegaloisienne.pdf)

### [M] 有限分歧版本的正上同调接口

Youness Mazigh, **On Iwasawa theory of Rubin–Stark units and narrow class groups**, *Glasgow Mathematical Journal* **61** (2019), **673–691**。

- 准确定位：**§2.2, p.677；Proposition 2.4, p.678**。
- [期刊 PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/4785782F32A5BD9AB97A7D2EBCF2A748/S0017089518000435a.pdf/on-iwasawa-theory-of-rubin-stark-units-and-narrow-class-groups.pdf)
- [DOI: 10.1017/S0017089518000435](https://doi.org/10.1017/S0017089518000435)

## 7. 核验范围、缺口和不作出的断言

**数学依赖已闭合的部分。** 在使用已发表的有限生成、Borel 秩定理、有限域 K 群计算、已证明的 QL 比较以及 [RW]／[BKO] 比较定理的前提下，(A)–(D) 的推导没有残留的猜想性步骤。实处修正、完成、逆极限、权的移位和有限系数额外项均已明确处理。

**文献访问层面的有限缺口。** [QFF] 的 Theorem 8 原页本次未直接取得；定理编号由作者另一原始论文交叉确认，公式由已核查论文交叉核验。[QFG] 的大体积原书扫描以可检索全文核查，图像渲染未成功；故其定理文本与书目信息可核，但不声称完成了该页的图像核验。[DF] 核查的是作者上传的全文文本。[WNR] 未逐页重审全部证明；本文采用 [N, Theorem 3.2] 明确陈述的既有定理，不冒称重新证明范剩余定理。这些是审计覆盖范围，不应混称为 2-主消失或奇素数约化仍有数学漏洞。

**没有完成、也没有假称完成的任务。** 本文不计算所有奇素数的类群特征部分，不证明这些部分对全部 \(k,\ell\) 都消失，不提供未经证明的显式素数上界，不把任何有限范围数值验证升级为全称定理，也不声称该分析已通过 Lean 检查。

**最终可复用接口。**

\[
\boxed{
\begin{gathered}
K_{8k+4}(\mathbb Z)\text{ 有限},\qquad K_{8k+4}(\mathbb Z)\{2\}=0,\\
\ell\ne2:\quad
K_{8k+4}(\mathbb Z)\{\ell\}
\simeq H^2_{\mathrm{cont}}(\mathbb Z[1/\ell],\mathbb Z_\ell(4k+3)),\\
H^2_{\mathrm{cont}}=0
\iff H^2_{\mathrm{et}}(\mathbb Z[1/\ell],\mathbb F_\ell(4k+3))=0
\iff A_\ell^{[\omega^{-(4k+2)}]}=0.
\end{gathered}}
\]

以上是把消失问题严密约化到奇素数计算所需的完整逻辑链。
