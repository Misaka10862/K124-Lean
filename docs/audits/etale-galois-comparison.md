# 受限分歧 Galois 上同调与 étale H²：权 63 的比较审计

**问题。** 设 \(\ell\) 为奇素数，\(X=\operatorname{Spec}\mathbb Z[1/\ell]\)，\(\mathcal M=\mu_\ell^{\otimes63}\)。证明它的普通 étale 二次上同调与 \(G_{\mathbb Q,\{\ell,\infty\}}\) 的连续 Galois 二次上同调之间的比较；检查实处、pro-\(\ell\) 替换、系数及极限方向，并审计指定 Mathlib 提交的接口。

**形式化目标版本。** Lean `4.33.1`；Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。本文所附 `RestrictedGaloisEtaleH2Core.lean` 只形式化三个纯代数接口，不是整个算术比较定理。已经逐项阅读相关固定版本源码；**没有安装或运行 Lean，文件尚未编译，不声称内核验收通过。**

## 0. 结论及证明状态

固定几何泛点 \(\bar\eta:\operatorname{Spec}\overline{\mathbb Q}\to X\)。令 \(G_S\) 为在每个有限素数 \(p\ne\ell\) 处不分歧的最大代数扩张的 Galois 群，允许实处复化。则有自然的、从 Galois 侧指向 étale 侧的同构

\[
\boxed{\kappa^2_{X,\bar\eta}:H^2_{\mathrm{cont}}(G_S,\mathbb F_\ell(63))
\xrightarrow{\ \sim\ }H^2_{\mathrm{et}}(X,\mu_\ell^{\otimes63}).} \tag{0.1}
\]

写成 étale 侧到 Galois 侧时，使用的是 \((\kappa^2_{X,\bar\eta})^{-1}\)。本题无需添加其他有限素数到 \(S\)，无需假设 \(\mathbb Q\) 含 \(\mu_\ell\)，无需实处标记、修正 étale 上同调、类数猜想或任意未证消失命题。所用的全局算术输入是已证明的理想类群有限性与 Brauer 群的局部—全球定理。

有两条独立的论证组织方式：

* **直接调用已核原著：** Milne [M-ADT]，II Proposition 2.9，印刷 pp.170–172，直接适用于这个完整 Galois 群及带扭曲的有限局部常值系数。
* **只证明所需低次比较：** 本文 §§4–6 在所有有限 étale 覆盖上逐类消去 \(H^1\)、\(H^2\)，再用连续 Hochschild–Serre 谱序列。无须先证明所有高次消失或调用上同调维数界。

特别地，\(\ell=3\) 时还可独立算得
\[
\boxed{H^2_{\mathrm{et}}(\operatorname{Spec}\mathbb Z[1/3],\mu_3^{\otimes63})
=H^2_{\mathrm{cont}}(G_{\mathbb Q,\{3,\infty\}},\mathbb F_3(63))=0.} \tag{0.2}
\]
对其他奇素数，本文证明比较同构，**不宣称共同的群均为零**。

## 1. 群、基点、作用与张量约定

### 1.1 完整受限分歧群

在固定的 \(\overline{\mathbb Q}\) 内令
\[
\mathbb Q_S=\bigcup_L L,
\quad G_S=\operatorname{Gal}(\mathbb Q_S/\mathbb Q),
\quad S=\{\ell,\infty\},
\]
其中 \(L/\mathbb Q\) 有限，在所有 \(p\ne\ell\) 的有限素点不分歧。取有限 Galois 子扩张组成的共尾系统也得到同一并。采用 Krull 拓扑；系数采用离散拓扑。

有限连通 étale 覆盖与这些扩张的对应给出
\[
\pi_1^{\mathrm{et}}(X,\bar\eta)\simeq G_S.
\]
这里采用让层茎具有通常**左** Galois 作用的约定。基点给出的同构是确定的；改变几何点或嵌入时，应同时携带基点变换及其系数同构，不能把某个未选定的根偷偷当成规范基。

\(X\) 没有把实点加入其通常的点集。符号中的 \(\infty\) 说明覆盖允许实处复化；它不是“要求实处完全分裂”的标记条件。Milne [M-ADT] p.170 在 Proposition 2.9 前明确识别了这里的 \(G_S\) 与基本群；[M-EC] Example 14.11，p.97，给出了 Dedekind 环的同一说明。

### 1.2 \(\mathbb F_\ell(63)\) 的含义

把根单位群 \(\mu_\ell\) 当作一个秩一的 \(\underline{\mathbb F_\ell}\)-模层：根的乘法对应模的加法，标量 \(a\) 对根的作用是 \(\zeta\mapsto\zeta^a\)。定义
\[
\mathcal M=\underbrace{\mu_\ell\otimes_{\underline{\mathbb F_\ell}}\cdots
\otimes_{\underline{\mathbb F_\ell}}\mu_\ell}_{63\text{ 因子}},
\quad
V=\mathcal M_{\bar\eta}.
\]
在这里使用 63 次 \(\mathbb Z\)-张量得到相同的 \(\ell\)-扭模；但**张量运算不是普通的根相乘映射**。对乘法写法的根群，映射 \((\zeta_1,\zeta_2)\mapsto\zeta_1\zeta_2\) 并不是所需的双线性映射。

选取一个本原 \(\ell\) 次根 \(\zeta\) 后，\(\zeta^{\otimes63}\) 是一个基。定义模 \(\ell\) 圆分特征
\[
g(\zeta)=\zeta^{\bar\chi_\ell(g)},\qquad
\bar\chi_\ell:G_S\longrightarrow\mathbb F_\ell^\times.
\]
它在 \(G_S\) 上有定义，因为 \(\mathbb Q(\zeta_\ell)/\mathbb Q\) 只可能在 \(\ell\) 处有限分歧。这个基下
\[
g\cdot t=\bar\chi_\ell(g)^{63}t. \tag{1.1}
\]
本文以 \(\mathbb F_\ell(63)\) 指这个模（或不选基时指内在的 \(V\)）。换根 \(\zeta\mapsto\zeta^a\) 将张量基乘以 \(a^{63}\)；比较对这项系数基变换自然。

对 \(p\ne\ell\)，算术 Frobenius 的根作用为 \(\zeta\mapsto\zeta^p\)，故它在 \(V\) 上作用为 \(p^{63}\bmod\ell\)；几何 Frobenius 作用为其逆 \(p^{-63}\)。复共轭 \(c\) 的作用为
\[
c|_V=(-1)^{63}=-1. \tag{1.2}
\]
本题的有限系数完全由这些约定决定，没有暗含 \(\mathbb Z_\ell\)、\(\mathbb Q_\ell\) 或 \(\mathbb Q_\ell/\mathbb Z_\ell\) 的系数变换。

### 1.3 自然映射的方向

有限 étale 局部系统与连续离散 \(\pi_1\)-模的对应，或下文谱序列的边缘映射，产生
\[
\kappa^n:H^n_{\mathrm{cont}}(G_S,V)\longrightarrow H^n_{\mathrm{et}}(X,\mathcal M).
\]
这是所需的原始比较。把它说成“先限制到泛点，再得到反向映射”是不准确的：泛点限制给出的是另一张相容图
\[
\begin{array}{ccc}
H^n(G_S,V)&\xrightarrow{\kappa^n}&H^n(X,\mathcal M)\\
\downarrow\mathrm{inf}&&\downarrow j^*\\
H^n(G_{\mathbb Q},V)&\xrightarrow{\sim}&H^n(\operatorname{Spec}\mathbb Q,\mathcal M|_{\mathbb Q}).
\end{array} \tag{1.3}
\]
左边是沿 \(G_{\mathbb Q}\twoheadrightarrow G_S\) 的 inflation。本文不靠假设这个 inflation 是同构来证明 \(\kappa^2\)。

## 2. 已核对的 \(K(\pi,1)\) 定理及其系数范围

### 2.1 Schmidt 的原论文确实覆盖含 \(\ell\) 的位置集合

Alexander Schmidt，*Rings of integers of type K(π,1)*，Documenta Mathematica **12** (2007), 441–471，**Proposition 2.3，p.446**：当 \(S\) 包含所有 \(p\) 上方素点时，相应的算术曲线是一个对 \(p\) 的 \(K(\pi,1)\)。其 Proposition 2.1（pp.444–445）规定了相关等价条件和系数范围。[S]

应用取 \(k=\mathbb Q,p=\ell,S_{\rm fin}=\{\ell\}\)。因此无需使用该论文关于“不含 \(p\) 的 tame 情形”的主结果，更无需按 tame 定理再加入额外素数。

**但存在一个不能略过的范围问题。** Schmidt 的系数表述使用离散 \(p\)-主的 **pro-\(p\) 基本群模**。不能在该表述中直接代入本题的 \(V\)：任意从 pro-\(\ell\) 群到 \(\mathbb F_\ell^\times\) 的连续同态都平凡，而 (1.2) 非平凡。特别地，\(V\) 不经 \(G_S\) 的最大 pro-\(\ell\) 商下降；\(\ell=3\) 也不例外。

该文 Proposition 2.3 的证明明确把比较分成
\[
H^i(G_S(\ell),A)\longrightarrow H^i(G_S,A)
\longrightarrow H^i_{\mathrm{et}}(X,\widetilde A).
\]
第一步引用 NSW Corollary 10.4.8；第二步指向 Milne II Proposition 2.9 或 Zink Proposition 3.3.1。**本审计没有把 NSW 或 Zink 的这些定位冒充为已亲自逐页核验；本题直接使用亲自核验的 Milne 完整群定理。**

### 2.2 直接适用的完整群定理

Milne，*Arithmetic Duality Theorems*, second edition (2006)，**II Proposition 2.9，p.170，证明 pp.171–172**：[M-ADT]

对算术曲线的仿射开子概形 \(U\) 及有限局部常值 \(\ell\)-主层，若 \(\ell\) 在 \(U\) 上可逆，则完整受限分歧群与普通 étale 上同调的自然比较为同构。原文用 locally constant \(\mathbb Z\)-constructible 层及 \(\ell\)-primary parts 表述，因而包含本题。

\(\mu_\ell\) 在 \(X\) 上有限 étale，故 \(\mathcal M\) 有限局部常值、被 \(\ell\) 杀死，且 \(X\) 仿射、\(\ell\) 可逆。所有假设满足，直接得到 (0.1)。这里没有“必须 \(\mathbb Q\) 含根单位”的前提，也没有对 \(\ell=3\) 的例外。

接下来的论证不把这个完整比较定理作为黑箱；只保留一般 étale 上同调工具和明确的全局算术定理。

## 3. 先固定全部极限方向

令 \(\mathscr L\) 为 \(\mathbb Q_S/\mathbb Q\) 的有限 Galois 子扩张，按包含排序。写
\[
U_L=\operatorname{Spec}O_L[1/\ell].
\]
若 \(L\subset L'\)，有 \(U_{L'}\to U_L\)。具体方向如下。

| 对象 | 过渡映射 | 极限 |
|---|---|---|
| 域、整数环 | \(L\hookrightarrow L'\)，\(O_L[1/\ell]\hookrightarrow O_{L'}[1/\ell]\) | 直极限 |
| 覆盖概形 | \(U_{L'}\to U_L\) | 逆极限 \(\widetilde X\) |
| 有限 Galois 群 | \(\operatorname{Gal}(L'/\mathbb Q)\twoheadrightarrow\operatorname{Gal}(L/\mathbb Q)\) | 逆极限 \(G_S\) |
| 覆盖的 étale 上同调 | \(\mathrm{res}_{L'/L}:H^b(U_L,\mathcal M_L)\to H^b(U_{L'},\mathcal M_{L'})\) | **直极限** \(D^b\) |
| 有限商群上同调 | 较粗商到较细商的 inflation | **直极限**给连续上同调 |

具体地，
\[
\widetilde X=\varprojlim_{L\in\mathscr L}U_L
=\operatorname{Spec}\!\left(\varinjlim_LO_L[1/\ell]\right),
\qquad
D^b=\varinjlim_{L,\mathrm{res}}H^b(U_L,\mathcal M_L). \tag{3.1}
\]
由 étale 上同调对仿射过渡逆系统的连续性，
\[
D^b\simeq H^b_{\mathrm{et}}(\widetilde X,\mathcal M_{\widetilde X}). \tag{3.2}
\]
精确参考为 Stacks **Theorem 59.51.3，tag `09YQ`**：要求各项 quasi-compact、quasi-separated，过渡态射仿射；此处均满足。[ST-CL]

对于有限离散 \(G\)-模 \(V\)，另有
\[
H^n_{\mathrm{cont}}(G,V)
=\varinjlim_{N\triangleleft_oG}H^n(G/N,V^N), \tag{3.3}
\]
索引随 \(N\) 缩小，映射为 inflation 加系数包含；取 \(N\subset\ker(G\to\operatorname{Aut}V)\) 的共尾系统后可把 \(V^N\) 写作 \(V\)。这与 (3.1) 的限制直系统不是同一个系统，不能混写。 对 (3.3) 可直接检查 cochains：连续映射 \(G^n\to V\) 在紧空间上局部常值，故经某个有限商 \((G/N)^n\) 因子化；再缩小 \(N\) 使其平凡作用于 \(V\)。余边界与这些 inflation 相容，阿贝尔群的 filtered colimit 正合，遂可在 cohomology 后取同一直极限。

**文献措辞警示。** [M-EC] Remark 14.10，p.97，在谈覆盖塔时出现 “passing to the inverse limit” 的措辞。逆极限是覆盖和 Galois 群；本题消类判据与上同调过渡必须按 (3.1)–(3.3) 的直极限理解。[ST-CL] 的显示公式明确给出正确方向。没有对 \(\ell^r\) 系数的逆极限，也没有本题需要处理的 \(\varprojlim^1\) 项。

## 4. 一般低次比较：把任务缩成逐类消失

有限 Galois 覆盖的 Hochschild–Serre（亦称 Cartan–Leray）谱序列及其极限版给出
\[
E_2^{a,b}=H^a_{\mathrm{cont}}(G_S,D^b)
\Longrightarrow H^{a+b}_{\mathrm{et}}(X,\mathcal M). \tag{4.1}
\]
可核作者来源为 [M-EC] **Theorem 14.9，p.96；Remark 14.10 和 Example 14.11，p.97**。有限阶段是通常群上同调，极限阶段是连续上同调。也可把 (4.1) 组织为有限覆盖谱序列的 filtered colimit，无须把无限覆盖当作有限 étale 态射。

### 引理 4.1：\(D^0=V\)

**假设：** 使用全部带几何点的连通有限 étale 覆盖，系数有限局部常值。**结论：** \(D^0\) 通过评价于提升后的几何点自然等于层茎 \(V\)，且保留 \(G_S\) 的作用。

证明：系数经某个有限覆盖变成常值；以后各连通覆盖上的截面就是这个有限模。不同覆盖上的这些识别通过几何点相容。此处不能把 \(D^0\) 错写成 \(V^{G_S}\)：后者是 \(X\) 上的全局截面。

### 引理 4.2：\(D^1=0\)

**假设：** 系数有限局部常值。**结论：** 每个有限覆盖上的每个 \(H^1\) 类在进一步有限 étale 覆盖后为零。

证明：\(H^1\) 类由系数群的 torsor 表示。有限局部常值群的 torsor 是有限 étale 覆盖，在自身上有典范截面。取与所选几何点相容的一个连通分支，必要时再取 Galois 闭包，便进入 \(\mathscr L\) 的一个后继项。这个证明不需要类域论。有限 torsor 与 \(H^1\) 的对应见 [M-EC] §11；该作者书的 Proposition 14.13，p.98，也表述了单连通覆盖的一次上同调消失。

### 引理 4.3：只需 \(D^2=0\)

若 \(D^1=D^2=0\)，则 (4.1) 的总次数 2 只有 \(E_2^{2,0}=H^2(G_S,V)\) 存活。唯一可能射入它的低页微分来自 \((0,1)\)，已为零；其他入射源有负索引，所有出射目标也有负纵索引。其他总次数 2 的分次项 \((1,1),(0,2)\) 均为零。因此边缘映射恰为 (0.1) 的同构。

这一步**不用** \(D^3=0\)，不用 \(\operatorname{cd}_\ell G_S\le2\)，也不用先假设完整 \(K(\pi,1)\)。仅由 \(D^1=0\) 就已经得到 \(\kappa^2\) 的单射性。

## 5. 在不增加分歧素数的条件下杀掉每个 \(H^2\) 类

下面给出 \(D^2=0\) 的独立证明。输入为有限 \(L\subset\mathbb Q_S\) 及
\[
\alpha\in H^2(U_L,\mathcal M_L).
\]
目标是构造有限 \(L'\subset\mathbb Q_S\)、\(L\subset L'\)，使 \(\operatorname{res}_{L'/L}\alpha=0\)。不同的类可以使用不同的覆盖；不要求一个有限覆盖杀掉整个无限塔的所有类。

### 5.1 第一步：只作允许的系数平凡化

令 \(F=L(\zeta_\ell)\)。多项式 \(T^\ell-1\) 在反演 \(\ell\) 后的根构成有限 étale 群，故此扩张未在 \(S\) 外引入分歧。\(F\) 为全虚域。选取 \(\zeta_\ell\) 给出拉回系数之间的同构
\[
\mathcal M_F\simeq\underline{\mathbb F_\ell}\simeq\mu_\ell.
\]
因此可以把拉回的类写为 \(\alpha_F\in H^2(U_F,\mu_\ell)\)。这个同构不是声称权 63 与权 1 在 \(\mathbb Q\) 上相同；仅是辅助覆盖上的选择，而且后续拉回持续使用同一个选择。

### 5.2 Kummer 序列：先取 Brauer 像

对任何 \(U_T=\operatorname{Spec}O_T[1/\ell]\)，因为 \(\ell\) 可逆，Kummer 序列给出自然短正合列
\[
0\longrightarrow\operatorname{Pic}(U_T)/\ell
\longrightarrow H^2(U_T,\mu_\ell)
\longrightarrow\operatorname{Br}'(U_T)[\ell]\longrightarrow0. \tag{5.1}
\]
这里 \(\operatorname{Br}'(U_T)=H^2(U_T,\mathbb G_m)\) 是上同调 Brauer 群；无需先把它与 Azumaya 代数的 Brauer 群识别。Kummer 的 étale 正合性见 [ST-K], **Lemma 59.28.1，tag `03PL`**。

记 \(\beta_F\) 为 \(\alpha_F\) 的 Brauer 像。

### 5.3 第二步：圆分塔杀掉 Brauer 像

**全局输入 B1。** 对全虚数域 \(T\)，普通 étale 上同调有自然单射
\[
\operatorname{Br}'(U_T)\hookrightarrow
\bigoplus_{w\mid\ell}\operatorname{Br}(T_w), \tag{5.2}
\]
像是局部不变量之和为零的核。精确引用为 [M-ADT] **II Proposition 2.1，pp.163–165，及 Remark 2.2(a)，p.165**。这是全局 Brauer 局部—全球定理在 \(S\)-整数上的形式，不是纯形式的覆盖论。

**局部输入 B2。** 对有限扩张 \(D/C\) 的非阿基米德局部域，
\[
\operatorname{inv}_D(\operatorname{res}_{D/C}b)
=[D:C]\operatorname{inv}_C(b). \tag{5.3}
\]
参考 [M-CFT] **III Theorem 2.1，p.103；公式 (29)，p.105**。\(\operatorname{Br}(C)\simeq\mathbb Q/\mathbb Z\)。这个乘数是局部总次数，不只是剩余域次数。

考虑 \(F_n=F(\zeta_{\ell^n})\)。对固定 \(w\mid\ell\)，令 \(C=F_w\)，它含 \(\mathbb Q_\ell(\zeta_\ell)\)。则
\[
[C(\zeta_{\ell^n}):C]
\quad\text{是}\quad\ell\text{ 的幂，且随 }n\text{ 无界}. \tag{5.4}
\]
第一点因为 \(\mathbb Q_\ell(\zeta_{\ell^n})/\mathbb Q_\ell(\zeta_\ell)\) 是 \(\ell\)-扩张。第二点可直接验证：\(\Phi_{\ell^n}(1+T)\) 是 Eisenstein 多项式，常数项为 \(\ell\)，其模 \(\ell\) 约化为 \(T^{(\ell-1)\ell^{n-1}}\)，所以
\[
[\mathbb Q_\ell(\zeta_{\ell^n}):\mathbb Q_\ell]
=(\ell-1)\ell^{n-1}.
\]
再用
\[
[C(\zeta_{\ell^n}):C]\ge
\frac{(\ell-1)\ell^{n-1}}{[C:\mathbb Q_\ell]}
\]
即可。Eisenstein 与局部次数的基础依据见 [M-ANT] **Proposition 7.55，pp.129–130**。

\(F\) 中只有有限个 \(w\mid\ell\)，所以可以同时取充分大的 \(n\)，使每个相应局部次数都被 \(\ell\) 整除。各完备化的根的嵌入不会改变这个结论：所有本原根生成同一个局部圆分扩张。令 \(T=F_n\)。由 (5.3)，\(\ell\)-扭类 \(\beta_F\) 的所有局部像在 \(T\) 中都为零，由 (5.2) 得
\[
\operatorname{res}_{T/F}\beta_F=0. \tag{5.5}
\]
每个 \(F_n/F\) 都只可能在 \(\ell\) 上分歧：在其他剩余特征处，添加 \(\ell^n\) 次单位根是有限 étale 操作。所以 \(T\subset\mathbb Q_S\)。

**不能替换成的论证：**“扩张次数被 \(\ell\) 整除，因此任意类的 restriction 为零”是错误的。这里使用的是各个局部 Brauer 不变量的明确乘次数公式和全局单射，缺一不可。

### 5.4 第三步：先取得 Picard 提升，再主化它

(5.5) 和 (5.1) 表明 \(\alpha_T\) 来自某个
\[
c\in\operatorname{Pic}(U_T)/\ell.
\]

**全局输入 P1。** 数域的理想类群有限，所以其 \(S\)-整数类群、也就是 \(\operatorname{Pic}(U_T)\)，有限。参考 [M-ANT] **Theorems 4.3–4.4，p.70**；局部化的理想对应见该书 **Proposition 3.23，p.55**。

令 \(C=\operatorname{Pic}(U_T)\)。有限阿贝尔群分解
\[
C=C\{\ell\}\oplus C\{\ell'\}
\]
中，乘 \(\ell\) 在第二项上可逆。因此 \(C\{\ell\}\to C/\ell C\) 满射。选取 \(c\) 的一个 \(\ell\)-主提升，取代表分式 \(S\)-理想 \(\mathfrak a\)，使
\[
\mathfrak a^{\ell^r}=(b),\qquad b\in T^\times. \tag{5.6}
\]
若该类已为零，直接结束；否则可取 \(r\ge1\)。

设 \(T'=T(\gamma)\)，\(\gamma^{\ell^r}=b\)。这是一个仍不在 \(S\) 外分歧的扩张。具体检查如下：对每个 \(\mathfrak p\nmid\ell\)，在 DVR \(O_{T,\mathfrak p}\) 中由 (5.6) 得
\[
b=\varpi^{\ell^r m}u,\qquad u\in O_{T,\mathfrak p}^{\times}.
\]
令 \(\delta=\gamma/\varpi^m\)，则 \(\delta^{\ell^r}=u\)。代数
\[
O_{T,\mathfrak p}[Z]/(Z^{\ell^r}-u)
\]
有限自由，且导数 \(\ell^r Z^{\ell^r-1}\) 在其中为单位，故有限 étale。它的域因子所对应的整闭包也不分歧。于是 \(U_{T'}\to U_T\) 有限 étale。

把 (5.6) 延拓到 \(O_{T'}[1/\ell]\)，有
\[
(\mathfrak aO_{T'}[1/\ell])^{\ell^r}
=(\gamma)^{\ell^r}.
\]
Dedekind 域的非零分式理想群无扭，故
\[
\mathfrak aO_{T'}[1/\ell]=(\gamma).
\]
因此所选 Picard 提升被杀掉，进而 \(\alpha_{T'}=0\)。必要时取 \(T'/\mathbb Q\) 的 Galois 闭包；有限 étale 覆盖的 Galois 闭包仍有限 étale，零类仍为零。

**为何先取 \(\ell\)-主提升？** 对任意类取任意阶数的根，可能在该阶数的其他素因子处制造新分歧。上述 \(\ell^r\)-次根构造准确避免了这个问题。

**为何要两次后继覆盖？** 先使 Brauer 像为零，才能在新的覆盖上选取 Picard 提升，再使这个提升为零。不能把“两个外项分别最终为零”误写成“同一次过渡的中间映射为零”。附带 Lean 文件中的 `kill_middle_in_two_steps` 正好证明这条两步图追逐。

### 5.5 结论

对任意有限覆盖和任意二次类，都构造了一个仍在允许系统中的后继覆盖杀掉它。因此
\[
\boxed{D^2=\varinjlim_{L,\mathrm{res}}H^2(U_L,\mathcal M_L)=0.} \tag{5.7}
\]
这个论证没有调用 Hilbert 主理想定理：主化使用有限类群、\(\ell\)-主分解和显式根扩张。但它仍依赖全局 Brauer 局部—全球定理，不能声称完全绕过全局类域论。

## 6. 完成比较，以及 \(\ell=3\) 的独立简化

### 6.1 一般奇素数

把 (5.7) 与引理 4.1–4.3 合并，得到 (0.1)。全过程未假设数域的类数与 \(\ell\) 互素；恰恰是可能出现的 \(\ell\)-主类由第三步处理。

对任意有限覆盖 \(U_L\)，不能假定 \(L\) 仍然只有一个 \(\ell\) 上素点。虽然基本圆分域具有这个性质，一般有限 étale 覆盖可能有多个。因此“所有覆盖的 Brauer 群自动为零”的捷径不成立；§5.3 正是为消除这个缺口。

### 6.2 \(\ell=3\)

因为 \(\mathbb F_3^\times\) 的阶为 2，\(63\equiv1\pmod2\)，所以 \(\mathcal M\simeq\mu_3\)。由 Kummer 短正合列，
\[
0\to\operatorname{Pic}(\mathbb Z[1/3])/3\to H^2(X,\mu_3)
\to\operatorname{Br}'(X)[3]\to0.
\]
第一项为零，因为 \(\mathbb Z[1/3]\) 是 PID。对于第三项，局部—全球序列把它嵌入
\[
\operatorname{Br}(\mathbb Q_3)[3]\oplus\operatorname{Br}(\mathbb R)[3].
\]
实数 Brauer 群只有 2-扭，因此第二项为零。局部不变量总和为零便迫使唯一的 3-进不变量为零。因此 \(\operatorname{Br}'(X)[3]=0\)，从而 étale \(H^2\) 为零。

仅由引理 4.2 已知比较在次数 2 单射，所以 Galois \(H^2\) 也为零。这给出不经过 §5 全套消类的特殊证明。

注意没有证明也没有使用 \(\operatorname{Br}'(\mathbb Z[1/3])=0\)；它的 2-主部分并非上述论证所杀掉的对象。对一般奇素数也不能直接把权 63 当作权 1：需要 \(\ell-1\mid62\)，而奇素数中只有 \(\ell=3\) 满足。

## 7. 限制、核心限制及实处：几项禁止混用的接口

### 7.1 限制与核心限制

对有限 étale 覆盖 \(f:Y\to X\)，度数 \(d\)，有
\[
\operatorname{cor}\circ\operatorname{res}=d
\quad\text{于 }H^n(X,\mathcal M).
\]
若覆盖 Galois，则反向复合是相应的共轭作用之和。精确的群上同调版本见 [M-CFT] **II Proposition 1.30，p.70**。

因此当 \((d,\ell)=1\) 时 restriction 单射。加入 \(\zeta_\ell\) 的次数整除 \(\ell-1\)，这一步一般**不会**杀掉非零类；它的作用是平凡化系数。若 \(\ell\mid d\)，仅知复合为零，绝不能推出 restriction 自身为零。甚至纯线性代数取 \(\mathrm{res}=1,\mathrm{cor}=0\) 就反驳这种推理。

在局部 Brauer 不变量下，restriction 是乘扩张次数，而 corestriction 保持不变量，见 [M-CFT] III (29)–(30)，p.105。不要把二者的箭头对调。

### 7.2 用圆分覆盖下降时必须保留扭曲

令 \(F=\mathbb Q(\zeta_\ell)\)，\(\Delta=\operatorname{Gal}(F/\mathbb Q)\)，\(Y=\operatorname{Spec}O_F[1/\ell]\)。\(|\Delta|=\ell-1\) 可逆，取不变量是正合函子。因此
\[
H^2(X,\mathcal M)
\simeq\left(H^2(Y,\underline{\mathbb F_\ell})\otimes_{\mathbb F_\ell}V\right)^\Delta. \tag{7.1}
\]
右端是同时作用在几何上同调及权 63 因子上的**对角作用**。不能删去 \(V\) 的作用，直接取无扭曲不变量。完整 Galois 群有同样的 Hochschild–Serre 下降公式。

这是另一种严谨组织方式，不是“必须把问题改成以 \(F\) 为基域”的附加假设。本文的消类证明只在辅助覆盖上作选择，最终比较仍在 \(X\) 上。

### 7.3 实处与最大 pro-\(\ell\) 商

本题使用普通 étale site，完整群允许实处复化。由于 \(\ell\) 为奇数，阶 2 的群作用取不变量可平均化，所以
\[
H^j(C_2,W)=0\quad(j>0)
\]
对所有 \(\mathbb F_\ell[C_2]\)-模 \(W\) 成立；对本题的符号作用，\(H^0(C_2,V)=0\) 也成立。但这不允许把完整群改成要求所有实处完全分裂的另一个群。

Schmidt p.446 的“奇 \(p\) 时可略去 \(S_\infty\)”是 **pro-\(p\)** 扩张的陈述：奇数次 \(p\)-扩张不可能在实处发生阶 2 分歧。本题 \(V\) 的复共轭作用却非平凡，所以不能先丢掉这部分群再使用原来的系数。

本文不处理 \(\ell=2\)。相应的实处修改、2-上同调维数及局部作用必须另行分析，不能从本题推得。

## 8. 假设—结论—依赖的编号引理清单

| 编号 | 假设 | 结论 | 依赖及状态 |
|---|---|---|---|
| L1 | \(X=\operatorname{Spec}\mathbb Z[1/\ell]\)，固定 \(\bar\eta\) | \(\pi_1(X,\bar\eta)=G_S\) | 有限 étale 覆盖与不分歧扩张；[M-ADT] p.170；[M-EC] Ex.14.11 |
| L2 | \(\ell\) 奇，\(\mathcal M=\mu_\ell^{\otimes63}\) | 层茎为 \(\bar\chi_\ell^{63}\)，实共轭为 \(-1\) | 张量及圆分特征定义；本文 §1 |
| L3 | 仿射有限覆盖塔，有限局部常值系数 | \(D^b=\mathrm{colim}_{res}H^b\)；(4.1) | [ST-CL] 09YQ；[M-EC] Thm14.9/Rem14.10 |
| L4 | 全部有限 étale 覆盖 | \(D^0=V,D^1=0\) | 层茎及有限 torsor；本文 §4 |
| L5 | \(\ell\) 在 \(U_T\) 上可逆 | Kummer 短正合列 (5.1) | [ST-K] 03PL；长正合列 |
| L6 | \(T\) 全虚、\(S_T\) 含 \(\ell\) 上素点 | (5.2) 的 Brauer 单射及不变量关系 | 全局 Brauer 定理；[M-ADT] II2.1/2.2(a) |
| L7 | 有限局部域扩张 | restriction 对不变量乘局部次数 | 局部类域论；[M-CFT] III2.1、(29) |
| L8 | \(T\) 含 \(\mu_\ell\) | 圆分塔在各 \(w\mid\ell\) 的局部次数最终被 \(\ell\) 整除 | Eisenstein + 次数界；本文 §5.3；[M-ANT]7.55 |
| L9 | \(\beta\in\operatorname{Br}'(U_T)[\ell]\) | 进一步允许覆盖杀掉 \(\beta\) | L6–L8 |
| L10 | \(c\in\operatorname{Pic}(U_T)/\ell\) | 进一步允许覆盖杀掉 \(c\) | 类群有限；\(\ell\)-主提升；根扩张与导数；本文 §5.4 |
| L11 | \(\alpha\in H^2(U_L,\mathcal M_L)\) | 进一步允许覆盖杀掉 \(\alpha\) | 先平凡化，再 L5、L9、L10，必须两步图追逐 |
| L12 | L11 对所有有限覆盖成立 | \(D^2=0\) | filtered colimit 的逐类零判据 |
| L13 | L3、L4、L12 | \(\kappa^2\) 为同构 | 第一象限谱序列总次数 2 的边缘映射 |
| L14 | \(\ell=3\) | 两侧 \(H^2\) 都为零 | 权约化、PID、Brauer 单射、L4 给出的比较单射 |
| L15 | \(d\) 在系数域可逆、\(\mathrm{cor}\,\mathrm{res}=d\) | restriction 单射 | 纯线性代数；不把 \(d=0\) 情形误用为消类 |

数学结论已经由上述证明和已核明的经典定理闭合；下节的“缺项”是指定 Mathlib 版本尚需实现/适配的形式化接口，不是这里尚存的数学猜想。

## 9. Mathlib 固定提交的源码审计

下列名称来自实际打开的固定提交文件，不是根据旧文档推测。行号为该提交文件中的 1-based 行号；网页解析行号通常从 0 开始，故两者相差 1。源码入口见 §12 的 [ML-*]。

### 9.1 已确认可复用的声明

| 文件／准确声明 | 固定源码定位 | 本题可复用内容与限制 |
|---|---|---|
| `AlgebraicGeometry.Scheme.smallEtaleTopology` | [ML-ET], L45–52 | 普通小 étale site 已有，不需要自建拓扑 |
| `AlgebraicGeometry.Scheme.pointSmallEtale` | [ML-EP], L56–61 | 从 `Spec (.of Ω) ⟶ S`、`IsSepClosed Ω` 构造几何点；不等于已识别算术基本群 |
| `CategoryTheory.Sheaf.H`、`CategoryTheory.Sheaf.H.map` | [ML-SH], L49–55、L100–104 | 阿贝尔层的 Ext 型上同调及系数函子性；要求相应 sheafify/Ext 实例 |
| `CategoryTheory.Sheaf.cohomologyPresheaf`、`H'` | [ML-SH], L71–80 | 固定 site 内对象的上同调预层；跨 site 拉回及本题覆盖系统仍需适配 |
| `TopRep.homogeneousCochains`、根命名空间的 `continuousCohomology` | [ML-CC], L103–120 | **连续上同调的定义已存在**，值在 `TopModuleCat`；与通常离散模定义的完整桥接仍需核验/补齐 |
| `ContinuousCohomology.cochainsMap`、`map`、`map_comp` | [ML-CF], L95–101、L135–150 | 对 `φ : H →ₜ* G` 及相容系数映射产生 \(H^n(G,X)\to H^n(H,Y)\)，箭头与 restriction/inflation 相符 |
| `ContinuousCohomology.zeroIso` | [ML-C0], L77–80 | 已有 H⁰ 与不变量的同构；该 LowDegree 文件没有现成的本题 H² 比较 |
| `modularCyclotomicCharacter`、`modularCyclotomicCharacter.spec` | [ML-CHI], L184–201 | 给含足够根单位的域的环自同构定义模 n 圆分特征及根作用公式 |
| `IsPrimitiveRoot.autToPow_eq_modularCyclotomicCharacter` | [ML-CHI], L213–224 | 显式本原根与内在圆分特征的转换 |
| `FiniteGaloisIntermediateField.finGaloisGroup`、`finGaloisGroupMap` | [ML-GAL], L59–71 | 有限 Galois 子域及限制映射，明确使用反包含索引 |
| `InfiniteGalois.continuousMulEquivToLimit`、`InfiniteGalois.profiniteGalGrp` | [ML-GAL], L293–312 | 一般 Galois 群的 profinite / 逆极限包装；尚需构造特定的 \(\mathbb Q_S\) |
| `CategoryTheory.PreGaloisCategory`、`CategoryTheory.PreGaloisCategory.FiberFunctor` | [ML-GCAT], L58–88 | 抽象 Galois 范畴和纤维函子；不能因此宣称已得到本题 arithmetic étale equivalence |
| `NumberField.RingOfIntegers.instFintypeClassGroup` | [ML-CL], L55–56 | 数域整数环的类群有限性已形式化；S-整数 Picard 商的对应仍需接口 |
| `X_pow_sub_C_irreducible_iff_of_prime_pow` | [ML-KUM], L136–140 | 域论 Kummer 根扩张的代数工具；不是 étale Kummer 短正合列 |
| `Module.DirectLimit.of_f`、`exists_of`、`of.zero_exact` | [ML-DL], L88–100、L247–250 | 真实的直极限关系、代表选取与最终为零判据 |
| `AddCommGroup.DirectLimit.induction_on`、`of_f`、`of.zero_exact` | [ML-DL], L286–297 | 附带 Lean 文件直接使用；不需自建巨大极限抽象 |

**需要校正的一种旧式审计说法。** `GroupCohomology/Basic.lean` 的旧 TODO 提到 profinite/continuous cohomology；不能仅据此声称固定提交“没有连续群上同调”。同一提交中已经有 `ContCohomology/Basic.lean` 和 `Functoriality.lean`。另一方面，不能把普通 `groupCohomology`（全部函数 cochains）与 `continuousCohomology` 默认当成同一个对象。[ML-GC], [ML-CC], [ML-CF]

`ContCohomology/Basic.lean` 自身仍把与通常多变量连续 cochains 的桥接及适当长正合列列在 TODO 中。本题需要把有限离散表示、连续 cochains、filtered colimit、HS 谱序列真正接起来，而不是只因存在一个名为 `continuousCohomology` 的定义就宣布比较已可调用。

### 9.2 分阶段形式化计划与明确待建项

**阶段 A：系数与受限群。** 复用数域、分式域、分离闭包、Krull 拓扑和 [ML-GAL]；定义在 \(S\) 外不分歧的有限子扩张系统及其并，证明 Galois 性和 \(G_S\) 的 profinite 包装。把 [ML-CHI] 限制到固定底域的自同构，证明特征通过 \(G_S\) 因子化、连续、以及第 63 次张量作用。上述受限分歧系统和层茎识别是本次未核到现成整体声明的接口。

**阶段 B：étale 几何与有限局部系统。** 复用 [ML-ET]/[ML-EP]/[ML-SH]，实例化 \(X=\operatorname{Spec}\mathbb Z[1/\ell]\)。建立 \(\mu_\ell\) 的有限 étale 表示、\(\underline{\mathbb F_\ell}\)-模结构、63 次张量和相应层茎。建立有限 étale 覆盖与受限扩张的等价及基点兼容。抽象 Galois 范畴的存在不是这个算术实例的替代。

**阶段 C：低次几何上同调。** 建立 torsor-H¹、étale Kummer 正合列、\(\operatorname{Pic}\) 与分式理想类的同构、拉回的自然性，以及 (5.1) 的短正合列。`KummerExtension.lean` 中的域扩张引理不提供这些 sheaf/Ext 陈述。

**阶段 D：算术消类。** 类群有限性可直接复用。仍需 S-整数类群对应、有限阿贝尔群的 \(\ell\)-主代表选择、局部根扩张 finite-étale 判据的算术应用、分式理想主化自然性；并需局部 Brauer 不变量、全局 Brauer 单射、restriction 乘局部次数等重型定理。本次未核到把这些定理接到 `Sheaf.H` 的可调用声明。一般 Brauer 群或中心单代数的定义不能替代 ABHN。

**阶段 E：极限与连续比较。** 先复用附带 Lean 文件，把类的最终消失转换成直极限的零性。仍需把这个具体直极限识别为普覆盖 étale H¹/H²、建立与 [ML-CC] 定义相容的连续 Hochschild–Serre 谱序列及其边缘映射，最后证明自然性与 (1.3) 的相容图。只需总次数 2 的低次精确接口，不必一次完成任意次数的全部谱序列理论。

这些是**未确认有现成声明、故在此计划中列为待建的接口**，不是对整个仓库作未经穷尽检索的“绝不存在”断言。

### 9.3 不应误用现有 ℓ-adic 命名

`AlgebraicGeometry.Scheme.ellAdicSheaf` 和 `AlgebraicGeometry.Scheme.EllAdicCohomology` 确实存在于 [ML-LADIC]，L56–68，但它们在 pro-étale site 上构造 \(\mathbb Z_\ell\) 系数；文件还把与经典 étale 定义的比较列为 TODO。本题是小 étale site 上一个固定的有限 \(\mu_\ell^{\otimes63}\) 系数，不能直接拿这些 ℓ-adic 对象替换。

## 10. 附带的独立 Lean 核心及其边界

附带文件：`RestrictedGaloisEtaleH2Core.lean`，只需 `import Mathlib`，没有占位证明、没有新公理，也不导入此前交付的文件。其命名空间为 `RestrictedGaloisEtaleH2Core`，含六个证明脚本：

| 声明 | 形式化的结论 |
|---|---|
| `kill_middle_in_two_steps` | 相容中间正合图中，先杀右项，再杀中间类的左项提升，最终杀掉中间类 |
| `directLimit_eq_zero_of_eventually_zero` | 每个有限阶段元素最终为零，则直极限每个元素为零 |
| `directLimit_subsingleton_of_eventually_zero` | 上述条件推出直极限为零群，按 `Subsingleton` 表达 |
| `eventually_zero_of_directLimit_subsingleton` | 在真正的 `DirectedSystem` 假设下证明逆向 |
| `directLimit_subsingleton_iff` | 最终消类与直极限零性的完整等价 |
| `restriction_injective_of_transfer` | \(\mathrm{cor}\circ\mathrm{res}=c\) 且域中 \(c\ne0\)，则 restriction 单射 |

第一条定理的三个输入组可分别实例化为
\[
P_L=\operatorname{Pic}(U_L)/\ell,\quad
H_L=H^2(U_L,\mu_\ell),\quad
B_L=\operatorname{Br}'(U_L)[\ell].
\]
它只假设中间项的精确性、左右自然性、H 的复合规律及外项逐类消失；没有把 H 的消失作为输入。最后的 transfer 引理同样不构造真实 cohomological corestriction，只形式化度数可逆时的线性代数结论。

**编译状态。** 未运行 Lean。特别是依赖索引的 `DirectedSystem` 实例合成、直极限归纳的隐参数推断和最终 scalar `simp` 步骤，仍须实际编译确认。源码阅读及数学证明不是内核验证的替代；本文件也没有任何名为“étale-Galois H² 已形式化”的虚假包装定理。

## 11. 审计收束：没有留下什么，尚未做什么

数学层面，(0.1) 无条件成立，且既有原著定理直接支持，也有上述只到次数 2 的独立论证。\(\ell=3\) 的两侧零性已另证。没有要求额外 S 素点、加入根单位到原始底域、改有限系数、改实处 site 或使用 pro-\(\ell\) 替代。

本次没有逐行重新证明全局 Brauer 局部—全球定理、类群有限性或一般 étale Hochschild–Serre 理论；这些明确列为经典已证输入，并给出准确出处。也没有宣称这些输入及其全部连接已在指定 Mathlib 内实现。

附带 Lean 只处理精确图与直极限等可分离代数核心；未安装、运行或远程编译 Lean。所有交付限于本次聊天附件。

## 12. 原始资料、作者版和固定版本源码

以下页码均指**印刷页码**。PDF 页序号从 1 起时另有前置页偏移；本文明确给出关键页，避免把网页解析标题误当页码。

### 数学资料

**[S]** Alexander Schmidt, *Rings of integers of type K(π,1)*, Documenta Mathematica 12 (2007), 441–471. [作者版](https://www.mathi.uni-heidelberg.de/~schmidt/papers/kpi1.pdf)；[期刊原版](https://ems.press/content/serial-article-files/26010?nt=1)。§2，Proposition 2.1，pp.444–445；Proposition 2.3 及其证明和实处 remark，p.446。作者版该命题在 pp.5–6；核查以期刊 p.446 为准。

**[M-ADT]** J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006. [作者 PDF](https://www.jmilne.org/math/Books/ADTnot.pdf)。II Proposition 2.9，pp.170–172；II Proposition 2.1，pp.163–165；Remark 2.2(a)，p.165。所核 PDF 中印刷 p.170 是 PDF 第178页，印刷 p.165 是第173页。主比较的原文定义完整 \(G_S\) 和层茎，不仅是最大 pro-\(\ell\) 商。

**[M-EC]** J. S. Milne, *Lectures on Étale Cohomology*, v2.21, 22 March 2013. [作者 PDF](https://jmilne.org/math/CourseNotes/LEC.pdf)。Theorem 14.9，p.96；Remark 14.10、Example 14.11，p.97；Proposition 14.13，p.98；§11 为 torsor-H¹。该文件的 PDF 第96页即印刷 p.96。§3 是基本群；不要把同章关于代数闭域上仿射曲线的 Theorem 14.14 当成数域整数环定理。

**[M-CFT]** J. S. Milne, *Class Field Theory*, v4.03, 6 August 2020. [作者入口](https://www.jmilne.org/math/CourseNotes/CFT.pdf)；[同版本公开镜像](https://williamjayed.github.io/CFT.J.S.Milne.pdf)。III Theorem 2.1，p.103；III (29)–(30)，p.105；II Proposition 1.30，p.70；IV Example 2.14(e)，pp.130–131 给出全局 Brauer exact sequence。作者服务器部分后续请求超时，局部不变量公式用同版本镜像实际截图核验；镜像 PDF 第114页是印刷 p.105。

**[M-ANT]** J. S. Milne, *Algebraic Number Theory*, v3.08, 19 July 2020. [作者 PDF](https://www.jmilne.org/math/CourseNotes/ANT.pdf)。Theorems 4.3–4.4，p.70，有限类群；Proposition 3.23，p.55，局部化的理想对应；Proposition 7.55，pp.129–130，Eisenstein 与全分歧。印刷 p.70 是 PDF 第72页。

**[ST-K]** Stacks Project, [Lemma 59.28.1, tag 03PL](https://stacks.math.columbia.edu/tag/03PL)，\(n\) 可逆时的小 étale Kummer 正合列；[§59.28, tag 03PK](https://stacks.math.columbia.edu/tag/03PK)，其 Picard 长正合列。

**[ST-CL]** Stacks Project, [Theorem 59.51.3, tag 09YQ](https://stacks.math.columbia.edu/tag/09YQ)，qcqs 概形的仿射过渡逆系统与 étale 上同调直极限。

### Mathlib：所有链接均固定同一个提交

**[ML-TOOL]** [lean-toolchain](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/lean-toolchain)：`leanprover/lean4:v4.33.1`。

**[ML-ET]** [AlgebraicGeometry/Sites/Etale.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/Sites/Etale.lean#L45-L52)。

**[ML-EP]** [AlgebraicGeometry/Sites/EtalePoint.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/Sites/EtalePoint.lean#L56-L61)。

**[ML-SH]** [CategoryTheory/Sites/SheafCohomology/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean#L49-L104)。

**[ML-CC]** [RepresentationTheory/Homological/ContCohomology/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RepresentationTheory/Homological/ContCohomology/Basic.lean#L102-L134)。

**[ML-CF]** [RepresentationTheory/Homological/ContCohomology/Functoriality.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RepresentationTheory/Homological/ContCohomology/Functoriality.lean#L95-L150)。

**[ML-C0]** [RepresentationTheory/Homological/ContCohomology/LowDegree.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RepresentationTheory/Homological/ContCohomology/LowDegree.lean#L77-L80)。

**[ML-GC]** [RepresentationTheory/Homological/GroupCohomology/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RepresentationTheory/Homological/GroupCohomology/Basic.lean)。这里的普通群上同调不能无证明替代连续版本。

**[ML-CHI]** [NumberTheory/Cyclotomic/CyclotomicCharacter.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Cyclotomic/CyclotomicCharacter.lean#L184-L224)。

**[ML-GAL]** [FieldTheory/Galois/Profinite.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/Galois/Profinite.lean)。

**[ML-GCAT]** [CategoryTheory/Galois/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/CategoryTheory/Galois/Basic.lean#L58-L88)。

**[ML-CL]** [NumberTheory/NumberField/ClassNumber.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/ClassNumber.lean#L51-L60)。

**[ML-KUM]** [FieldTheory/KummerExtension.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/FieldTheory/KummerExtension.lean#L136-L140)。

**[ML-DL]** [Algebra/Colimit/Module.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Algebra/Colimit/Module.lean#L256-L297)。

**[ML-LADIC]** [AlgebraicGeometry/Sites/ElladicCohomology.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/Sites/ElladicCohomology.lean#L56-L68)。
