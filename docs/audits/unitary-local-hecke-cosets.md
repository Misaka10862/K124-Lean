# 无分歧三维酉群的 Hecke 双陪集：格分类、有限环标签与轨道求和

日期：2026-11-28。

## 0. 结论与证明范围

设 \(E/F\) 为非阿基米德局部域的无分歧二次扩张，允许 \(\operatorname{char}F=2\)。记
\[
R=\mathcal O_F,\quad O=\mathcal O_E,\quad
k_0=R/\pi R=\mathbb F_q,\quad k=O/\pi O=\mathbb F_{q^2}.
\]
非平凡共轭记为 \(x\mapsto\bar x\)，它固定 \(\pi\)，在 \(k\) 上是 \(x\mapsto x^q\)。设 \(\Lambda\) 是三维自对偶 Hermitian 格，\(G=U(E\Lambda)\)，\(K=\operatorname{Stab}_G(\Lambda)\)。在下文约定的整 Witt 基中令
\[
a=\operatorname{diag}(\pi,1,\pi^{-1}).
\]

**主结论。** 右商 \(KaK/K\) 中的元素 \(gK\)，经 \(gK\mapsto g\Lambda\)，恰好对应所有自对偶且相对于 \(\Lambda\) 的 elementary-divisor 指数为 \((-1,0,1)\) 的格。它们的完整有限标签是
\[
\boxed{\mathcal P=\coprod_{\lambda\subset k^3\text{ 各向同性线}}
\{t\in k:\operatorname{tr}_{k/k_0}(t)=-c_\lambda\}.}
\tag{0.1}
\]
这里 \(c_\lambda\) 依赖于固定的归一化提升，定义见 §4；标签是一个仿射迹纤维，而不是未经选择的规范标量。

每条线有恰好 \(q\) 个标签，线的总数为 \(q^3+1\)，因此
\[
\boxed{|KaK/K|=|K\backslash KaK|=q(q^3+1)=q^4+q.}
\tag{0.2}
\]
特别地，\(q=2\) 时两者均为 **18**，不是 9。

左商 \(K\backslash KaK\) 使用 \(Kg\mapsto g^{-1}\Lambda\)。右商的一组代表取逆，才自动得到左商的一组代表；原来那组代表通常不同时适用于两侧。

本文件给出完整直接证明，包括整 Witt 基识别、剩余特征 2、模 \(\pi^2\) 输入判据及共轭轨道的重复度。**核心结论不依赖完整的 Cartan 分解、Bruhat–Tits 楼宇或局部 Hermitian 格分类定理。** 外部原文只用于核对邻格构造、Hecke 约定，并指出一处不能照搬的“仅由模 \(\pi\) 线决定”的文献表述。

“可机检”在本文指给出有限环数据结构、等价判据、明确公式和可重复的有限核验；不声称已由 Lean 等证明助理形式化验证。

---

## 1. 矩阵、内积和左右商约定

向量一律为**列向量**，矩阵从左作用，\(g_1g_2x\) 表示先作用 \(g_2\)，再作用 \(g_1\)。取
\[
J=\begin{pmatrix}0&0&1\\0&1&0\\1&0&0\end{pmatrix},
\qquad
h(x,y)=\bar x^{\,T}Jy.
\tag{1.1}
\]
故 \(h\) 在**第二个变量线性**，第一个变量共轭线性，且
\[
h(x,x)=\bar x_1x_3+\bar x_2x_2+\bar x_3x_1.
\]
\(\Lambda=Oe_1\oplus Oe_2\oplus Oe_3\)。对任意矩阵定义
\[
B^\dagger=\bar B^{\,T},\qquad B^*=J^{-1}B^\dagger J.
\tag{1.2}
\]
于是 \(h(Bx,y)=h(x,B^*y)\)，\(G=\{g:g^*g=I\}\)，且 \(a\in G\)。

**星号不能混用。** 在 Witt 基中，\(MM^*=\pi^2I\) 使用的是 (1.2) 的伴随，不是普通共轭转置。若输入原本在 Gram 矩阵为 \(I\) 的整基中满足 \(MM^\dagger=\pi^2I\)，先取 \(C\in\mathrm{GL}_3(O)\) 满足 \(C^\dagger C=J\)，再用 \(C^{-1}MC\)。不能同时把 Gram 矩阵当成 \(I\)，又把 \(a\) 当作该基下的酉矩阵。

题设给定整 Witt 基。若其中中间向量的范数为 \(d\in R^\times\) 而非 1，可通过一个单位缩放归一化；所用单位范数满射有下面的直接证明。

### 引理 1：迹与单位范数

**假设：** \(E/F\) 无分歧二次扩张。

**结论：** \(\operatorname{tr}:k\to k_0\) 满射，每个纤维有 \(q\) 个元素；\(\operatorname{Tr}:O\to R\) 满射；\(N:O^\times\to R^\times\) 满射。

**证明。** \(x+x^q\) 是非零 \(k_0\)-线性映射：其多项式次数 \(q<q^2\)，不可能在整个 \(k\) 上恒为零。因此秩为 1，核大小为 \(q\)。提升一个剩余域迹为 1 的元素，再除以其单位迹，得到 \(\eta\in O\) 且 \(\operatorname{Tr}(\eta)=1\)。这证明整迹满射。

有限域单位范数 \(k^\times\to k_0^\times\) 满射。选好一阶范数提升后，逐次乘以 \(1+\pi^r z\)，利用
\[
N(1+\pi^r z)=1+\pi^r\operatorname{Tr}(z)+\pi^{2r}N(z),\qquad r\ge1,
\]
和剩余域迹满射逐阶修正，再取完备极限，得到任意指定单位范数。整个证明没有除以 2。∎

**标准 Gram 矩阵的显式转换。** 对于 Gram 矩阵为 \(I\) 的输入，选 \(\alpha\in O^\times\)、\(\beta\in O\) 满足 \(N(\alpha)=-1\)、\(\operatorname{Tr}(\beta)=-1\)。令
\[
v=(1,\alpha,0)^T,\qquad u=e_1+\beta v,\qquad C=(u\ e_3\ v).
\]
直接计算给出 \(C^\dagger C=J\)、\(\det C=-\alpha\in O^\times\)。因此前述整基变换确实存在，且在特征 2 也成立；没有把一个仅在域上存在的基变换误当成整基变换。

为避免不同文献对“左陪集/右陪集”的名称习惯，本文固定使用下表中的符号：

| 商集 | 陪集写法 | 对应的格 |
|---|---|---|
| 右商 \(KaK/K\) | \(gK\) | \(g\Lambda\) |
| 左商 \(K\backslash KaK\) | \(Kg\) | \(g^{-1}\Lambda\) |

这些对应是单射，因为 \(K\) 正是 \(\Lambda\) 的稳定子。

---

## 2. 首先校正题中的线

目标格满足
\[
\pi\Lambda\subset L\subset\pi^{-1}\Lambda.
\tag{2.1}
\]
所以 \(\pi L\subset\Lambda\)，题中原写法
\[
(\pi L+\Lambda)/\Lambda
\]
恒为零，不能作为所需的线。

正确对象先是
\[
\widetilde\lambda_L=(L+\Lambda)/\Lambda
\subset\pi^{-1}\Lambda/\Lambda.
\]
经乘 \(\pi\) 的同构
\[
\pi^{-1}\Lambda/\Lambda\xrightarrow{\sim}\Lambda/\pi\Lambda,
\qquad x+\Lambda\longmapsto\pi x+\pi\Lambda,
\]
得到
\[
\boxed{\lambda_L=(\pi L+\pi\Lambda)/\pi\Lambda\subset\Lambda/\pi\Lambda.}
\tag{2.2}
\]
一般不能将 (2.2) 写成 \(\pi L/\pi\Lambda\)，因为未必有 \(\pi\Lambda\subset\pi L\)。

例如
\[
a\Lambda=O\pi e_1\oplus Oe_2\oplus O\pi^{-1}e_3,
\qquad \lambda_{a\Lambda}=ke_3.
\tag{2.3}
\]

### 引理 2：elementary divisors 的基本后果

**假设：** \(L\) 相对于 \(\Lambda\) 的指数为 \((-1,0,1)\)。

**结论：** (2.1) 成立；\(\lambda_L\) 为一维 \(k\)-子空间；若 \(H=L\cap\Lambda\)，则
\[
\Lambda/H\simeq k,\qquad L/H\simeq k.
\tag{2.4}
\]
两商的集合基数都是 \(q^2\)，不是 \(q\)。

**证明。** 按 elementary divisors 的定义，存在 \(\Lambda\) 的一个 \(O\)-基 \(f_1,f_2,f_3\)，使
\[
L=O\pi^{-1}f_1\oplus Of_2\oplus O\pi f_3.
\]
逐项计算即可。这里这个基不一定是 Witt 基；这一步仅为 \(\mathrm{GL}_3(O)\) 线性代数。∎

---

## 3. 中间超平面是唯一的

此后用 \(\widetilde x\)、\(\widetilde M\) 表示模 \(\pi\) 约化，始终保留上横线表示共轭。在 \(\widetilde\Lambda=\Lambda/\pi\Lambda\) 上记剩余 Hermitian 形式为 \(h_k\)。对各向同性线 \(\lambda\)，定义
\[
H_\lambda=\{x\in\Lambda:\widetilde x\in\lambda^\perp\}.
\tag{3.1}
\]
它包含 \(\pi\Lambda\)，且 \(H_\lambda/\pi\Lambda\) 是二维超平面。

### 引理 3：从自对偶格恢复线和超平面

**假设：** \(L=L^\#\)，且相对指数为 \((-1,0,1)\)。

**结论：** \(\lambda_L\) 各向同性，且
\[
\boxed{L\cap\Lambda=H_{\lambda_L}.}
\tag{3.2}
\]

**证明。** 取 \(w\in L\) 使 \(v=\pi w\) 的模 \(\pi\) 像生成 \(\lambda_L\)。\(L\) 整，所以
\[
h(v,v)=\pi^2h(w,w)\in\pi^2R;
\]
故该线各向同性。若 \(x\in L\cap\Lambda\)，则
\[
h(v,x)=\pi h(w,x)\in\pi O,
\]
故 \(x\in H_{\lambda_L}\)。两者在 \(\Lambda\) 中均有长度 1 的余商，因此相等。∎

只知道 \(\lambda\) 能确定 \(H_\lambda\)，却不能确定 \(L\)。丢掉下一阶提升会少算一个因子 \(q\)。

---

## 4. 归一化提升、迹方程和参数的良定义

对每条各向同性线 \(\lambda\)，固定一个非零生成向量 \(\widetilde v_\lambda\)，将其第一个非零坐标归一化为 1，并固定提升 \(v_{0,\lambda}\in\Lambda\)，该坐标也取为 1。简记为 \(v_0\)。定义
\[
c_\lambda=\left(\frac{h(v_0,v_0)}{\pi}\bmod\pi\right)\in k_0.
\tag{4.1}
\]
这是有定义的，因为 \(\widetilde v_\lambda\) 各向同性。

考虑
\[
v=v_0+\pi y,\qquad
L(v)=H_\lambda+O\pi^{-1}v,\qquad y\in\Lambda.
\tag{4.2}
\]
令
\[
t=h_k(\widetilde v_\lambda,\widetilde y)\in k.
\tag{4.3}
\]
范数展开给出
\[
h(v,v)=h(v_0,v_0)+\pi\operatorname{Tr}_{E/F}h(v_0,y)+\pi^2h(y,y),
\]
所以
\[
\boxed{h(v,v)\in\pi^2R
\iff \operatorname{tr}_{k/k_0}(t)=-c_\lambda.}
\tag{4.4}
\]
这是剩余域迹方程，不是除以 2 得到的方程。

### 引理 4：构造得到自对偶邻格

**假设：** \(\lambda,v_0,y,t\) 如上，且满足 (4.4)。

**结论：** \(L(v)\) 整、自对偶、相对指数为 \((-1,0,1)\)，并且
\[
L(v)\cap\Lambda=H_\lambda,\qquad \lambda_{L(v)}=\lambda.
\]

**证明。** \(v\) 原始且 \(\widetilde v\in\lambda\subset\lambda^\perp\)，故 \(v\in H_\lambda\)。于是
\(L(v)/H_\lambda\simeq k\)。若 \(b\pi^{-1}v\in\Lambda\)，由 \(v\) 原始得 \(b\in\pi O\)，从而该向量已在 \(H_\lambda\) 中；故交为 \(H_\lambda\)。

\(H_\lambda\) 自身整，\(h(v,H_\lambda)\subset\pi O\)，而 (4.4) 保证 \(h(\pi^{-1}v,\pi^{-1}v)\in R\)。因此 \(L(v)\) 整。又
\[
\operatorname{length}_O(\Lambda/H_\lambda)
=\operatorname{length}_O(L(v)/H_\lambda)=1,
\]
所以 \(L(v)\) 相对于 \(\Lambda\) 的行列式赋值为零，其整 Gram 矩阵行列式是单位，故自对偶。

取 \(\widetilde u\) 补足 \(\widetilde v\) 成为 \(\lambda^\perp\) 的基，再取 \(\widetilde z\notin\lambda^\perp\)。提升后
\[
H_\lambda=Ov\oplus Ou\oplus O\pi z,
\quad
L(v)=O\pi^{-1}v\oplus Ou\oplus O\pi z.
\]
这给出所需指数。∎

### 引理 5：参数不依赖于 \(y\) 的代表，且注入

**假设：** 固定 \(\lambda,v_0\)，令 \(v=v_0+\pi y\)、\(v'=v_0+\pi y'\)，二者满足 (4.4)。

**结论：**
\[
\boxed{L(v)=L(v')
\iff y-y'\in H_\lambda
\iff h_k(\widetilde v_\lambda,\widetilde y)=h_k(\widetilde v_\lambda,\widetilde y').}
\tag{4.5}
\]

**证明。** 若 \(y-y'\in H_\lambda\)，两个生成向量 \(v/\pi\)、\(v'/\pi\) 差在 \(H_\lambda\) 中，故格相同。反过来若格相同，它们的差 \(y-y'\) 同时在此格和 \(\Lambda\) 中；由引理 4，差在 \(H_\lambda\)。最后一个等价就是 (3.1)。∎

映射 \(\Lambda/H_\lambda\to k\)，\(y\mapsto h_k(\widetilde v_\lambda,\widetilde y)\)，是同构。因此每个允许的 \(t\) 都有提升，且不同 \(t\) 给出不同格。每条线恰有 \(q\) 个格。

### 引理 6：从任一目标格取提升，标签无歧义且覆盖

**假设：** \(L\) 自对偶、相对指数 \((-1,0,1)\)，并固定其线的 \(v_0\)。

**结论：** 存在 \(v\in\pi L\)，\(v\bmod\pi=\widetilde v_\lambda\)，且 \(L=L(v)\)。由它计算的 \(t\) 与选择无关。

**证明。** 由 (2.2) 可取这样的 \(v\)。\(v/\pi\) 在 \(L/H_\lambda\) 中非零，故生成此一维商，因此 \(L=L(v)\)。其范数在 \(\pi^2R\)，给出 (4.4)。任何另一选择 \(v'\) 满足
\[
v'-v\in\pi L\cap\pi\Lambda=\pi(L\cap\Lambda)=\pi H_\lambda.
\tag{4.6}
\]
故 \(y'-y\in H_\lambda\)，标签不变。

如需提升向量的归一化坐标恰好等于 1，可将 \(v\) 除以该坐标单位；剩余向量不变，(4.6) 仍适用。∎

### 4.1 改变辅助提升时的转换

同一归一化剩余向量下，若 \(v_0'=v_0+\pi z\)，则
\[
c_\lambda'=c_\lambda+\operatorname{tr}h_k(\widetilde v_\lambda,\widetilde z),
\qquad
t'=t-h_k(\widetilde v_\lambda,\widetilde z).
\tag{4.7}
\]
故迹方程协变，格本身不变，但标量 \(t\) 不应声称绝对独立于提升选择。

更一般地，若改用 \(v_0'=s v_0+\pi z\)，\(s\in O^\times\)，\(r=s\bmod\pi\)，相应的转换为
\[
c'=N(r)c+\operatorname{tr}\bigl(\bar r\,h_k(\widetilde v_\lambda,\widetilde z)\bigr),
\qquad
t'=N(r)t-\bar r\,h_k(\widetilde v_\lambda,\widetilde z).
\tag{4.8}
\]
有限计算应预先固定这些选择，不能在各个矩阵之间任意更换。

---

## 5. 显式整 Witt 基：确实覆盖 \(KaK\)，而非仅有 \(\mathrm{GL}_3\) 类型

### 5.1 剩余域中的两个坐标图

全部各向同性线恰为
\[
\lambda_{b,c}=k(1,b,c),\qquad
b,c\in k,\quad c+\bar c+b\bar b=0,
\tag{5.1}
\]
以及
\[
\lambda_\infty=ke_3.
\tag{5.2}
\]
因为第一坐标为零时，各向同性迫使第二坐标为零。

固定 \(b,c\) 的提升 \(B,C\in O\)，取
\[
v_0=(1,B,C)^T,\qquad
s_{b,c}=\frac{C+\bar C+B\bar B}{\pi}\in R,
\qquad c_\lambda=s_{b,c}\bmod\pi.
\tag{5.3}
\]
任一允许标签 \(t\) 可由 \(y=T e_3\) 表示，因为 \(h(v_0,e_3)=1\)。

**关键的精确提升。** 可以选择 \(T\in O\) 同时满足
\[
T\bmod\pi=t,\qquad \operatorname{Tr}(T)=-s_{b,c}.
\tag{5.4}
\]
事实上，先任取提升 \(T_0\)；迹方程保证 \(-s_{b,c}-\operatorname{Tr}(T_0)\in\pi R\)，用引理 1 选 \(z\) 的迹等于其除以 \(\pi\) 的商，取 \(T=T_0+\pi z\)。

置
\[
D=C+\pi T,\qquad
v=(1,B,D)^T,\qquad
\nu=e_3,\qquad z=(0,1,-\bar B)^T.
\]
则直接计算
\[
h(v,v)=0,\quad h(\nu,\nu)=0,\quad h(\nu,v)=1,
\quad h(z,z)=1,\quad h(z,\nu)=h(z,v)=0.
\tag{5.5}
\]
所以列矩阵
\[
k_{b,c,t}=(\nu\ z\ v)=
\begin{pmatrix}
0&0&1\\
0&1&B\\
1&-\bar B&D
\end{pmatrix}\in K.
\tag{5.6}
\]
它的行列式为 \(-1\)，且
\[
H_{\lambda_{b,c}}=O\pi\nu\oplus Oz\oplus Ov,
\quad
L(\lambda_{b,c},t)=O\pi\nu\oplus Oz\oplus O\pi^{-1}v
=k_{b,c,t}a\Lambda.
\tag{5.7}
\]

在无穷图，取 \(v_0=e_3\)、\(c_\infty=0\)。对 \(\operatorname{tr}(t)=0\)，选 \(T\equiv t\pmod\pi\) 且 \(\operatorname{Tr}(T)=0\)，则
\[
k_{\infty,t}=
\begin{pmatrix}1&0&\pi T\\0&1&0\\0&0&1\end{pmatrix}\in K,
\qquad L(\lambda_\infty,t)=k_{\infty,t}a\Lambda.
\tag{5.8}
\]
这一步既没有用 \(1/2\)，也没有用无限次 Hensel 迭代：只需一次整迹修正。

### 引理 7：双陪集识别

**假设：** \(g\in G\)，或给定任一自对偶格 \(L\)。

**结论：**
\[
\boxed{
g\in KaK
\iff g\Lambda\text{ 的相对指数为 }(-1,0,1).
}
\tag{5.9}
\]
任一自对偶且具有该指数的格，均为唯一某标签的 \(k_{\lambda,t}a\Lambda\)。

**证明。** 正向：\(g=k_1ak_2\)，\(k_i\in K\)，所以 \(g\Lambda=k_1a\Lambda\)，指数不变。反向：引理 3–6 将 \(g\Lambda\) 化为某 \(L(\lambda,t)\)，(5.7)–(5.8) 给出 \(g\Lambda=k_{\lambda,t}a\Lambda\)。于是
\[
k_2=a^{-1}k_{\lambda,t}^{-1}g\in K,
\qquad g=k_{\lambda,t}a k_2.
\tag{5.10}
\]
单射由引理 5 和格恢复的线得到。∎

**已证：** 本题的 self-dual 格、指数 \((-1,0,1)\)、标签、\(KaK\) 之间的上述等价，由 (5.5)–(5.10) 的整 Witt 基直接证明。

**不能省略：** 单靠 Smith 标准形只得到 \(\mathrm{GL}_3(O)\) 的双陪集；若不用这里的整 Witt 基证明，则从该类型提升到 \(K\)-双陪集必须另用适用的 Cartan/同时 Witt 基定理。

### 5.2 可直接输出的代表矩阵

右商代表取 \(g_{\lambda,t}=k_{\lambda,t}a\)，**不是** \(ak_{\lambda,t}\)。其整分子为
\[
M_{b,c,t}=\pi g_{b,c,t}=
\begin{pmatrix}
0&0&1\\
0&\pi&B\\
\pi^2&-\pi\bar B&D
\end{pmatrix},
\quad D=C+\pi T,
\tag{5.11}
\]
以及
\[
M_{\infty,t}=\pi g_{\infty,t}=
\begin{pmatrix}
\pi^2&0&\pi T\\
0&\pi&0\\
0&0&1
\end{pmatrix}.
\tag{5.12}
\]
它们均原始，且 \(MM^*=M^*M=\pi^2I\)。

令 \(w=J\in K\)。有 \(waw^{-1}=a^{-1}\)，故 \(Ka^{-1}K=KaK\)。因此
\[
KaK=\coprod_{(\lambda,t)\in\mathcal P}g_{\lambda,t}K
=\coprod_{(\lambda,t)\in\mathcal P}K g_{\lambda,t}^{-1}.
\tag{5.13}
\]
左商代表的顺序是
\[
g_{\lambda,t}^{-1}=a^{-1}k_{\lambda,t}^{-1}=M_{\lambda,t}^*/\pi.
\tag{5.14}
\]
特别注意：所有 \(g_{\lambda,t}=k_{\lambda,t}a\) 本身都在同一个左商陪集 \(Ka\) 中。这是“同一组右商代表也可直接用于左商”错误的显式反例。

---

## 6. 精确计数及 \(q=2\) 的完整核查

### 引理 8：计数

**假设：** 同主定理。

**结论：** 各向同性线有 \(q^3+1\) 条，每条有 \(q\) 个格，两侧商集均有 \(q(q^3+1)\) 个元素。

**证明。** 在 (5.1) 中，\(b\) 有 \(q^2\) 个选择；给定 \(b\)，方程 \(\operatorname{tr}(c)=-N(b)\) 有 \(q\) 个解，因此该图有 \(q^3\) 条线；再加 (5.2)。每条线的第二标签满足一个满射迹方程，有 \(q\) 个解。由 (5.13) 得两侧基数。∎

### 6.1 九条线，十八个标签

令 \(k=\mathbb F_4=\{0,1,\omega,\omega^2\}\)，\(\omega^2+\omega+1=0\)。有
\[
\operatorname{tr}(0)=\operatorname{tr}(1)=0,
\quad \operatorname{tr}(\omega)=\operatorname{tr}(\omega^2)=1,
\quad N(b)=1\ (b\ne0).
\]
九条线的归一化向量恰为
\[
\begin{gathered}
(1,0,0),\quad (1,0,1),\\
(1,1,\omega),\quad (1,1,\omega^2),\\
(1,\omega,\omega),\quad (1,\omega,\omega^2),\\
(1,\omega^2,\omega),\quad (1,\omega^2,\omega^2),\\
(0,0,1).
\end{gathered}
\tag{6.1}
\]
对每条线，其第二标签为
\[
\begin{cases}
\{0,1\},&c_\lambda=0,\\
\{\omega,\omega^2\},&c_\lambda=1.
\end{cases}
\tag{6.2}
\]
所以无论提升怎样选，都是 \(9\times2=18\)。

可以预先为各线选范数恰为零的提升，使所有 \(c_\lambda=0\)，此时统一使用 \(t=0,1\)。但对任意指定的朴素提升，不能不计算 \(c_\lambda\) 就宣称第二标签总是 \(0,1\)。

### 6.2 混合特征的具体检验：\(F=\mathbb Q_2\)

取 \(E=\mathbb Q_2(\omega)\)，其中仍有 \(\omega^2+\omega+1=0\)，\(\pi=2\)，\(\bar\omega=\omega^2\)。用 \(0,1,\omega,\omega^2\) 作坐标提升。

| 剩余线 | 选定 \(v_0\) | \(h(v_0,v_0)\) | \(c_\lambda\) | 允许的 \(t\) |
|---|---|---:|---:|---|
| \(k(1,0,0)\) | \((1,0,0)\) | 0 | 0 | \(0,1\) |
| \(k(1,0,1)\) | \((1,0,1)\) | 2 | 1 | \(\omega,\omega^2\) |
| \(k(1,b,c)\)，\(b\ne0,c\in\{\omega,\omega^2\}\) | \((1,B,C)\) | 0 | 0 | \(0,1\) |
| \(ke_3\) | \(e_3\) | 0 | 0 | \(0,1\) |

令
\[
\theta=1+2\omega,\qquad \operatorname{Tr}_{E/F}(\theta)=0,
\qquad \theta\equiv1\pmod2.
\tag{6.3}
\]
在 \(c_\lambda=0\) 的八条线上，(5.11)–(5.12) 中取 \(T=0,\theta\)。对特殊线 \(k(1,0,1)\)，取 \(T=\omega,\omega^2\)，因为这两个整元素的迹都是 \(-1\)。这样直接给出全部 18 个精确矩阵。

尤其，虽然剩余域中 \(1\) 的迹为零，整域中 \(\operatorname{Tr}(1)=2\ne0\)。不能用整提升 \(T=1\) 代替所需的**精确迹零**提升来宣称 (5.8) 的矩阵酉；但用 \(T=1\) 仅构造满足模 \(4\) 范数条件的格仍可行，随后需做精确迹修正。

本文的本地附加核验使用 \(\mathbb Z[\omega]/(\omega^2+\omega+1)\) 中的精确整数运算，确认了这 18 个矩阵均满足 \(MM^*=M^*M=4I\)，并在 \(O/4O\) 中确认右商标签恰有 18 个。原矩阵列表的左商标签只有 1 个；取伴随得到逆代表后，左商标签为 18 个。这与 (5.13)–(5.14) 完全一致。这个有限算例是复核，不代替一般证明。

### 6.3 一般 \(q=2\) 与等特征 2

若 \(F\) 是剩余域为 \(\mathbb F_2\) 的任意混合特征局部域，朴素向量 \((1,0,1)\) 的修正常数是 \((2/\pi)\bmod\pi\)，可能为 0，也可能为 1；并非只由 \(q\) 决定。

在 \(F=\mathbb F_2((\pi))\)、\(E=\mathbb F_4((\pi))\) 中取常数提升，(6.1) 的全部向量本来就各向同性，可直接取 \(T=0,1\)。所有一般证明仍成立。

---

## 7. 原始整矩阵输入：有限环中的“不漏不重”证书

这里“原始”意为矩阵元素生成单位理想，即**至少有一个单位元素**，不要求每列或每行都原始。

### 引理 9：输入自动位于指定双陪集

**假设：** \(M\in M_3(O)\)，\(MM^*=\pi^2I\)，且 \(M\) 原始。

**结论：** \(g=M/\pi\in KaK\)，\(g^{-1}=M^*/\pi\)。矩阵 \(M\) 的 elementary-divisor 指数为 \((0,1,2)\)。

**证明。** 在域上 \(M\) 可逆，\(M^*=\pi^2M^{-1}\)，所以 \(M^*M=\pi^2I\)，\(g\) 酉。因为 \(M^*\) 整，
\[
\pi^2\Lambda\subset M\Lambda\subset\Lambda.
\]
因此 \(M\) 的三个指数 \(d_1\le d_2\le d_3\) 满足 \(0\le d_i\le2\)。行列式给出
\[
N(\det M)=\pi^6,\qquad 2v_E(\det M)=6,
\]
故 \(d_1+d_2+d_3=3\)。原始性给出 \(d_1=0\)，于是只能为 \((0,1,2)\)。\(g\Lambda\) 自对偶、相对指数为 \((-1,0,1)\)，再由引理 7 得结论。赋值等式中的 2 是整数乘法，在域特征 2 时同样有效。∎

### 7.1 只用 \(R_2=O/\pi^2O\) 的标签算法

固定 §4 的归一化 \(v_{0,\lambda}\bmod\pi^2\)。

对右商中的 \((M/\pi)K\)：

1. 计算 \(\lambda=\operatorname{im}(\widetilde M:k^3\to k^3)\)。引理 9 保证它是一条各向同性线。
2. 取 \(\widetilde M\) 的任一非零列，其整列记作 \(w\)。取 \(\lambda\) 的归一化主元坐标 \(r\)，在 \(R_2\) 中令 \(v=w_r^{-1}w\)。
3. 计算
   \[
   \widetilde y=(v-v_{0,\lambda})/\pi\pmod\pi,
   \qquad t=h_k(\widetilde v_\lambda,\widetilde y).
   \tag{7.1}
   \]
   此处除以 \(\pi\) 指 \(\pi O/\pi^2O\simeq k\)，不是在 \(R_2\) 中求 \(\pi^{-1}\)。
4. 输出 \(\operatorname{Label}_+(M)=(\lambda,t)\)，并核验 \(\operatorname{tr}(t)=-c_\lambda\)。

因为 \(v\in M\Lambda=\pi g\Lambda\)，引理 6 证明选列、选单位提升和生成元均不影响标签。

对左商中的 \(K(M/\pi)\)，使用
\[
\boxed{\operatorname{Label}_-(M)=\operatorname{Label}_+(M^*).}
\tag{7.2}
\]
这对应的是 \(g^{-1}\Lambda\)，而非 \(g\Lambda\)。

给定有限列表 \((M_j)_{j\in I}\)，每个输入都满足引理 9 的精确假设，则
\[
\boxed{\{(M_j/\pi)K:j\in I\}\text{ 恰好不漏不重}
\iff (\operatorname{Label}_+(M_j))_{j\in I}\text{ 恰好各取遍 }\mathcal P\text{ 一次}.}
\tag{7.3}
\]
等价地：\(|I|=q(q^3+1)\)，且标签两两不同。左商换用 \(\operatorname{Label}_-\)。

**核验边界：** 已知精确等式 \(MM^*=\pi^2I\) 后，陪集分类只需模 \(\pi^2\) 数据；但仅凭这个等式在有限精度下成立，不能反推原矩阵满足精确酉条件。

### 7.2 两个独立的有限环等价判据

不愿选择提升的实现可直接用子模
\[
P_M=\operatorname{im}(M:R_2^3\to R_2^3)
=M\Lambda/\pi^2\Lambda.
\tag{7.4}
\]
由于 \(\pi^2\Lambda\subset M\Lambda\)，完整格 \(M\Lambda\) 就是 \(P_M\) 在 \(\Lambda\) 中的逆像。因此
\[
(M/\pi)K=(N/\pi)K\iff P_M=P_N.
\tag{7.5}
\]
\((\lambda,t)\) 只是 (7.4) 的压缩标签。

还可使用矩阵乘法：
\[
\boxed{
\begin{aligned}
(M/\pi)K=(N/\pi)K
&\iff M^*N\equiv0\pmod{\pi^2},\\
K(M/\pi)=K(N/\pi)
&\iff NM^*\equiv0\pmod{\pi^2}.
\end{aligned}}
\tag{7.6}
\]
证明是分别检查 \(g_M^{-1}g_N\in K\) 和 \(g_Ng_M^{-1}\in K\)。这些商矩阵已知酉；在整 Gram 基中，酉矩阵整便自动有整逆，因而属于 \(K\)。(7.6) 的乘积顺序不可交换。

### 7.3 机器接口的最小规格

```text
Input:
  O/(pi^2), its involution, piO/(pi^2) identified with k;
  J; the exact isometry and primitivity certificates for each M;
  one normalized v0(lambda) modulo pi^2 for every isotropic line.

ExpectedLabels:
  enumerate (1,b,c) with trace(c)+norm(b)=0, together with (0,0,1);
  for each line compute c_lambda;
  enumerate t with trace(t)=-c_lambda.

CheckRight:
  compute Label_+(M) for each input;
  require the resulting multiset to equal ExpectedLabels with multiplicity one.

CheckLeft:
  apply CheckRight to the adjoint matrices M*.

IndependentPairCheck:
  use M* N = 0 mod pi^2 for equality in the right quotient;
  use N M* = 0 mod pi^2 for equality in the left quotient.
```

---

## 8. 输入共轭轨道：稳定子、重复度和“半迹”

“半迹”本身未指定归一化。这里明确把**从双侧共轭和降为单侧陪集转移和**的算子称为半迹；它不是 \(\tfrac12\operatorname{Tr}_{E/F}\)，也没有隐含的系数 \(1/2\)。下面同时给出未归一化和平均归一化。

### 8.1 必须使用陪集稳定子，而非只用矩阵中心化子

设 \(\Gamma\le K\) 是有限群，输入由 \(M_j\) 的 \(\Gamma\)-共轭轨道给出。记 \(g_j=M_j/\pi\)。在右商上，
\[
(\gamma g_j\gamma^{-1})\Lambda=\gamma(g_j\Lambda),\qquad \gamma\in\Gamma.
\tag{8.1}
\]
这里用到 \(\gamma^{-1}\Lambda=\Lambda\)，不是某个向量或函数的不变性。

定义
\[
H_j^+=\operatorname{Stab}_\Gamma(g_j\Lambda)
=\Gamma\cap g_jKg_j^{-1},
\quad
C_j=C_\Gamma(M_j).
\tag{8.2}
\]
则 \(C_j\subset H_j^+\)。矩阵共轭轨道有 \([\Gamma:C_j]\) 个元素，但其不同右商标签只有 \([\Gamma:H_j^+]\) 个；每个标签重复
\[
[H_j^+:C_j]
\tag{8.3}
\]
次。不同矩阵共轭轨道也可能投影到同一个标签轨道，必须再比较标签。

因此应先在有限环中计算各标签的 \(\Gamma\)-轨道，合并相同标签轨道；选取互异轨道代表后，核验其并集为 \(\mathcal P\)。这比只核验矩阵轨道大小之和可靠。

对任意（不必有限的）子群 \(\Gamma\le K\)，标签作用仍有有限像，且 \(\Gamma/H_j^+\) 有限；下面的陪集转移和仍有意义。只有矩阵共轭轨道的有限基数公式和除以 \(|\Gamma|\) 的平均公式需要这里的有限群假设。

左商用
\[
H_j^-=\Gamma\cap g_j^{-1}Kg_j,
\tag{8.4}
\]
和 \(\operatorname{Label}_-(M_j)\)，不能以 \(H_j^+\) 代替。

### 8.2 标签作用只需模 \(\pi^2\)

把 \(v=v_{0,\lambda}+\pi y\) 乘以 \(\gamma\bmod\pi^2\)，重新归一化主元，再按 (7.1) 取标签，就是 \(\gamma\) 的作用。

特别地，\(K(\pi^2)=\ker(K\to\mathrm{GL}_3(R_2))\) 对所有标签作用平凡。枚举只需 \(\Gamma\) 的有限环像；不需要假设整个 \(K\) 到 \(U(R_2)\) 的约化映射满射。

一个显式仿射公式如下。若
\(\widetilde\gamma\widetilde v_\lambda=r\widetilde v_{\lambda'}\)，取 \(u\in O^\times\) 提升 \(r^{-1}\)，写
\[
u\gamma v_{0,\lambda}=v_{0,\lambda'}+\pi z.
\]
则
\[
\boxed{t'=N(r)^{-1}t+h_k(\widetilde v_{\lambda'},\widetilde z).}
\tag{8.5}
\]
这也说明仅知道 \(\gamma\bmod\pi\) 一般不足以计算第二标签的作用。

### 引理 10：共轭轨道压缩为单侧半迹

**假设：** \(\rho:G\to\operatorname{Aut}(W)\) 是一个左表示，\(w\in W^K\)。已选好全部互异右商标签轨道的代表 \(g_jK\)，稳定子为 \(H_j=H_j^+\)。

**结论：** 以每个陪集权重 1 定义的 Hecke 算子满足
\[
\boxed{
T_aw
=\sum_j\sum_{\gamma H_j\in\Gamma/H_j}
\rho(\gamma)\rho(g_j)w.
}
\tag{8.6}
\]

**证明及不变性使用位置。** 原始的轨道和为
\[
\begin{aligned}
\sum_{\gamma H_j}\rho(\gamma g_j\gamma^{-1})w
&=\sum_{\gamma H_j}\rho(\gamma)\rho(g_j)\rho(\gamma^{-1})w\\
&=\sum_{\gamma H_j}\rho(\gamma)\rho(g_j)w.
\end{aligned}
\tag{8.7}
\]
**第二个等号正是使用 \(w\in W^K\) 和 \(\Gamma\subset K\) 的地方。** 此外，原始 Hecke 和对右商代表的独立性使用 \(\rho(gk)w=\rho(g)w\)；左乘任意 \(k\in K\) 只置换这些右商陪集，故总和仍在 \(W^K\) 中。

此外，\(z_j=\rho(g_j)w\) 为 \(H_j\)-不变，因为
\[
\rho(h)z_j=\rho(g_j)\rho(g_j^{-1}hg_j)w=\rho(g_j)w,
\quad h\in H_j.
\tag{8.8}
\]
这里再次使用 \(K\)-不变性，保证单侧和不依赖 \(\gamma H_j\) 的代表。∎

定义
\[
\operatorname{HT}_{\Gamma/H}(z)
=\sum_{\gamma H\in\Gamma/H}\rho(\gamma)z,\qquad z\in W^H.
\tag{8.9}
\]
则 (8.6) 是 \(T_aw=\sum_j\operatorname{HT}_{\Gamma/H_j}(\rho(g_j)w)\)。若系数环允许除以群阶，还可写为
\[
\operatorname{HT}_{\Gamma/H}(z)
=\frac1{|H|}\sum_{\gamma\in\Gamma}\rho(\gamma)z
=[\Gamma:H]e_\Gamma z,
\quad e_\Gamma=\frac1{|\Gamma|}\sum_{\gamma\in\Gamma}\rho(\gamma).
\tag{8.10}
\]
在不能除以群阶的系数环中，应保留 (8.9) 的未归一化公式。

若未经去重而对整个矩阵共轭轨道求和，则
\[
\sum_{\gamma C_j\in\Gamma/C_j}\rho(\gamma g_j\gamma^{-1})w
=[H_j:C_j]\operatorname{HT}_{\Gamma/H_j}(\rho(g_j)w).
\tag{8.11}
\]
因此简单把矩阵共轭轨道全加起来，可能得到带额外重复度的算子。

对左商，用 \(Kg_j\) 及 \(\rho(g_j^{-1})w\)，稳定子换成 (8.4)。完整左商算子写作 \(\sum_{Kg}\rho(g^{-1})w\)，与 (8.6) 一致，因为 \(Ka^{-1}K=KaK\)。不能在左商代表上无条件使用 \(\rho(g)w\)。

### 8.3 函数版本：到底能删去哪一个因子

设 \(f\) 右 \(K\)-不变，采用
\[
(T_af)(x)=\sum_{gK\in KaK/K}f(xg).
\tag{8.12}
\]
则某轨道的贡献为
\[
\boxed{
\sum_{\gamma H_j}f(x\gamma g_j\gamma^{-1})
=\sum_{\gamma H_j}f(x\gamma g_j).
}
\tag{8.13}
\]
此处正是由右 \(K\)-不变性删掉最右的 \(\gamma^{-1}\)。一般不能继续删掉 \(x\) 与 \(g_j\) 之间的 \(\gamma\)，也不能把该和替换为轨道大小乘 \(f(xg_j)\)。

在 Haar 测度 \(\operatorname{vol}(K)=1\) 下，(8.12) 对应 \(\mathbf1_{KaK}\)。若采用平均 Hecke 算子，整式还要除以 \(q(q^3+1)\)；该归一化不改变陪集分类。

---

## 9. 原文出处与一处需要纠正的文献用法

以下页码均优先给**所链接作者 PDF 的印刷页码**，不把它们冒充期刊连续页码。

### 9.1 已核对的原始研究资料

**[DS]** Neil Dummigan and Sebastian Schönnenbeck, *Automorphic forms on Feit’s Hermitian lattices*, *Experimental Mathematics* **30** (2021), no. 4, 557–574；作者接受稿日期 2019-04-01。

- [作者接受稿 PDF](https://eprints.whiterose.ac.uk/145797/1/Hecke8.pdf)。
- §2，公式 (1)–(2)，作者稿 p.3：\(h(v,w)=v^\dagger w\) 的列向量及第二变量线性约定。
- §3.1，公式 **(12)**，作者稿 **p.5**：\((Tf)(x)=\sum_i f(x\gamma_i)\)，其中双陪集分解为 \(\coprod_i\gamma_iK\)。
- **Definition 3.2，p.5**：以两个长度 1 的交商定义 Hermitian 邻格。
- **Proposition 3.3，p.6**：邻格集合是相应双陪集作用于基准格的轨道；其原证明使用 Cartan 分解。本文件 §5 用显式 Witt 基独立完成本题需要的特例。

**[GV]** Matthew Greenberg and John Voight, *Lattice methods for algebraic modular forms on classical groups*, in *Computations with modular forms*, Contributions in Mathematical and Computational Sciences **6**, Springer (2014), 147–179。

- [作者网站版本 `orthohecke-240123.pdf`](https://jvoight.github.io/articles/orthohecke-240123.pdf)。
- §2，公式 **(3)–(4)**，作者版 **pp.5–6**：右商分解与 Hecke 求和，明确以右 \(K\)-不变性保证代表无关。
- **Theorem 4.1、Proposition 4.2，p.12**：外部 Cartan 分解路线。
- **Proposition 4.4，pp.13–14**：非分裂情形的同时 Witt 基与 elementary divisors；此文有其自身的整体/局部假设。本文件没有用它代替对剩余特征 2 的直接证明。
- **Propositions 5.3–5.4，pp.16–17**：从足够高阶各向同性提升构造邻格，并反向恢复提升。其 \(\mathfrak q=\mathfrak P\bar{\mathfrak P}\) 在本题不分歧非分裂处是 \((\pi^2)\)，不是仅 \((\pi)\)。对应构造正是本文件的 \(H_\lambda+O\pi^{-1}v\)。
- [作者列出的勘误 PDF](https://jvoight.github.io/articles/orthohecke-errata.pdf)，日期 **2024-01-23**，p.1；本次取得的版本列出两项，未涉及下面的秩一断言。

这些 PDF 的相关页已用页面图像核对，尤其注意共轭符号、\(\mathfrak P\bar{\mathfrak P}\) 和陪集方向。

### 9.2 不能照搬“秩一只需模 \(\pi\) 线”的断言

[GV] 作者网站版本 **Proposition 5.6，p.18，最后一句**，在秩一情形下将邻格等价进一步简化为模 \(\mathfrak P\) 的线相同。若按其通常的 \(\Lambda/\mathfrak P\Lambda\) 中的像来理解，这句话不能用于本题的无分歧非分裂 Hermitian 情形。

更早的 [arXiv:1209.2460v1](https://arxiv.org/pdf/1209.2460v1) 中，**Proposition 5.3 最后断言，p.16**，以及 **Corollary 5.5，p.17**，也有仅由一阶线确定邻格的表述。不能以这些表述推出本题陪集数为 \(q^3+1\)。

这里有一个不依赖外部文献的直接反例。选 \(\theta\in O^\times\)，使
\(\operatorname{Tr}_{E/F}(\theta)=0\) 且 \(\theta\bmod\pi\ne0\)；先提升非零的剩余迹零元素，再用 \(\pi\) 倍整迹修正即可得到这样的 \(\theta\)。取
\[
X=Oe_3,\qquad X'=O(e_3+\pi\theta e_1).
\]
两者均为原始的秩一**精确各向同性**子模，并有相同的一阶像 \(ke_3\)。它们的共同中间格为
\[
H=O\pi e_1\oplus Oe_2\oplus Oe_3.
\]
但邻格是
\[
L_0=H+O\pi^{-1}e_3,
\qquad
L_\theta=H+O(\pi^{-1}e_3+\theta e_1).
\tag{9.1}
\]
二者不同：若相同，其两个显示生成元之差 \(\theta e_1\) 应属于
\(L_0\cap\Lambda=H\)，这与 \(\theta\) 为单位矛盾。

因此，本题所需的修正不是一个猜想或待查定理，而是 §4 已证明的精确关系：保留第二标签，并按 \(y-y'\in H_\lambda\) 取商。这里指出的是所链接版本中特定语句在本题范围内的失效；本文件不依赖该语句。

---

## 10. 依赖图与最终核验表

| 引理 | 假设 | 结论 | 依赖 |
|---|---|---|---|
| 1 | 无分歧二次扩张 | 迹满射、单位范数满射 | 有限域线性代数、完备性 |
| 2 | 指数 \((-1,0,1)\) | 包含关系、两个长度 1 商 | DVR 基变换 |
| 3 | 自对偶且上述指数 | 各向同性线、唯一中间超平面 | 2、整性 |
| 4 | 迹标签满足方程 | 构造自对偶格及指数 | 1、范数展开、行列式 |
| 5 | 同线、固定提升 | 参数良定义及单射 | 3.1、4 |
| 6 | 任一目标自对偶格 | 标签恢复与覆盖 | 2、3、5 |
| 7 | 酉矩阵或目标格 | 与 \(KaK\) 的等价 | 1、3–6、显式 (5.6)、(5.8) |
| 8 | 同主定理 | 两侧基数 \(q^4+q\) | 1、5–7、两坐标图 |
| 9 | 原始 \(M\)、\(MM^*=\pi^2I\) | 输入属于 \(KaK\) | DVR 指数、行列式、7 |
| 10 | \(K\)-不变向量、标签轨道分解 | 单侧半迹公式 | 群作用、轨道稳定子、不变性 |

可供后续形式化的有限对象是 \(R_2\)、\(k/k_0\)、非退化三维 Hermitian 模、归一化各向同性线、迹纤维及矩阵像子模。待连接的局部域接口只有：整迹提升、格与有限环子模的逆像对应、以及引理 9 的精确酉假设。

最终结论无剩余特征 2 的例外：
\[
\boxed{
KaK/K\ \simeq\ \mathcal P\ \simeq\ K\backslash KaK,
\qquad |\mathcal P|=q(q^3+1),\qquad q=2\Rightarrow |\mathcal P|=18.
}
\]
其中两个商到 \(\mathcal P\) 的映射分别使用 \(g\Lambda\) 与 \(g^{-1}\Lambda\)，不能互换。完整性由整 Witt 基证明；不漏不重由模 \(\pi^2\) 标签证明；轨道求和须按陪集稳定子去重，并只在明确的 \(K\)-不变性等式中删去共轭因子。


---

## 附录 A：可独立运行的精确 \(q=2\) 核验

以下程序仅使用 Python 标准库，不读写外部数据，不联网。它使用整数对表示 \(a+b\omega\)，先验证精确酉等式，再在 \(O/4O\) 中验证标签；请勿以禁用断言的 `python -O` 模式执行。它是 §6.2 的可重复算例，不是对一般局部域证明的替代。

```python
# Exact arithmetic in Z[w]/(w^2+w+1), then finite-ring labels modulo 4.
from itertools import product
Z=(0,0); O=(1,0); W=(0,1); W2=(-1,-1)
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[0],-x[1])
def sub(x,y): return add(x,neg(y))
def mul(x,y):
    a,b=x;c,d=y
    return (a*c-b*d,a*d+b*c-b*d)
def bar(x): return (x[0]-x[1],-x[1])
def sc(n,x): return (n*x[0],n*x[1])
def md(x,n):return tuple(a%n for a in x)
def summ(xs):
    s=Z
    for x in xs:s=add(s,x)
    return s
def matmul(A,B):return [[summ(mul(A[i][k],B[k][j]) for k in range(3)) for j in range(3)] for i in range(3)]
def star(A): return [[bar(A[2-j][2-i]) for j in range(3)] for i in range(3)]
def h(x,y):return summ(mul(bar(x[i]),y[2-i]) for i in range(3))
I4=[[sc(4,O) if i==j else Z for j in range(3)] for i in range(3)]
theta=(1,2)
matrices=[]; intended=[]
for B in [Z,O,W,W2]:
    for C in ([Z,O] if B==Z else [W,W2]):
        Ts=[W,W2] if (B==Z and C==O) else [Z,theta]
        for T in Ts:
            D=add(C,sc(2,T))
            M=[[Z,Z,O],[Z,sc(2,O),B],[sc(4,O),neg(sc(2,bar(B))),D]]
            matrices.append(M)
            intended.append(((md(O,2),md(B,2),md(C,2)),md(T,2)))
for T in [Z,theta]:
    matrices.append([[sc(4,O),Z,sc(2,T)],[Z,sc(2,O),Z],[Z,Z,O]])
    intended.append(((Z,Z,O),md(T,2)))
allring=list(product(range(4),repeat=2))
def inverse4(x):
    return next(y for y in allring if md(mul(x,y),4)==O)
def lift2(x):
    return {(0,0):Z,(1,0):O,(0,1):W,(1,1):W2}[x]
def label(M):
    col=next([M[i][j] for i in range(3)] for j in range(3) if any(md(M[i][j],2)!=Z for i in range(3)))
    p=next(i for i,x in enumerate(col) if md(x,2)!=Z)
    v=[md(mul(inverse4(md(col[p],4)),x),4) for x in col]
    lam=tuple(md(x,2) for x in v)
    v0=[lift2(x) for x in lam]
    yy=[tuple(((v[i][j]-v0[i][j])//2)%2 for j in range(2)) for i in range(3)]
    t=md(h(v0,yy),2)
    return lam,t
assert len(matrices)==18
assert all(matmul(M,star(M))==I4 and matmul(star(M),M)==I4 for M in matrices)
r=[label(M) for M in matrices];l=[label(star(M)) for M in matrices]
assert r==intended
assert len(set(r))==18 and len(set(l))==1
assert [label(star(star(M))) for M in matrices] == r
print('Exact Z[w] identities MM*=M*M=4I: 18/18')
print('Distinct right-coset labels modulo 4: 18')
print('Left-coset labels of the same right-representative list: 1 (as expected)')
print('Distinct left-coset labels of the inverse representative list: 18')
print('Right list, and inverse list on the left, both complete: yes')
```

预期输出：

```text
Exact Z[w] identities MM*=M*M=4I: 18/18
Distinct right-coset labels modulo 4: 18
Left-coset labels of the same right-representative list: 1 (as expected)
Distinct left-coset labels of the inverse representative list: 18
Right list, and inverse list on the left, both complete: yes
```
