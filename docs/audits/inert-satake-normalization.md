# 惰性素点三阶酉群的距离二 Hecke 算子：高度、模函数与 Satake 归一化审计

日期：2026-11-28。  
范围：公开局部数学问题；包括剩余特征 2 和等特征 2。本文不审计任何全局 K 群消失结论。

## 0. 结论及必须固定的约定

设 \(E/F\) 是非阿基米德局部域的无分歧二次扩张，
\[
R=\mathcal O_F,\qquad O=\mathcal O_E,\qquad
k_0=\mathbb F_q,\qquad k=\mathbb F_{q^2},\qquad Q=q^2.
\]
取 \(\pi\in F\) 为两域共同的均匀化元，令 \(v_E(\pi)=1\)。这里
\[
|\pi|_F=q^{-1},\qquad |\pi|_E=Q^{-1}=q^{-2}.
\tag{0.1}
\]
列向量、矩阵从左作用，采用
\[
J=\begin{pmatrix}0&0&1\\0&1&0\\1&0&0\end{pmatrix},\qquad
\langle u,v\rangle=\bar u^{\,T}Jv,\qquad
M^*=J^{-1}\bar M^{\,T}J.
\tag{0.2}
\]
内积在**第二变量线性**。上横线仅表示 \(E/F\) 共轭；模 \(\pi\) 的像记为 \(\widetilde{\phantom{x}}\)。令
\[
\Lambda=O^3,\quad G=U(\Lambda\otimes_OE),\quad
K=\operatorname{Stab}_G(\Lambda),\quad
a=\operatorname{diag}(\pi,1,\pi^{-1}),\quad D=KaK.
\]

给定本原、精确各向同性的 \(x\in\Lambda\)，定义**有符号高度**
\[
(r\Lambda)\cap Ex=\pi^{h_x(r)}Ox.
\tag{0.3}
\]
故格在该方向扩大时高度是负数。这个定义不是以 \(q\) 为底的有符号相对指数对数；后者等于 \(2h_x(r)\)。下文右商总是 \(D/K\)，即陪集 \(rK\)。

**主结论：**
\[
\boxed{\#\{rK:h_x(r)=-1\}=1,\qquad
\#\{rK:h_x(r)=0\}=q-1,\qquad
\#\{rK:h_x(r)=1\}=q^4.}
\tag{0.4}
\]
对于稳定 \(Ee_1\) 的**上三角** Borel \(B=TN\)，用
\(d(bnb^{-1})=\delta_B(b)\,dn\) 定义模特征，则
\[
\boxed{\delta_B(a)=q^{-4},\qquad \delta_B^{1/2}(a)=q^{-2}.}
\tag{0.5}
\]
令 \(\operatorname{vol}(K)=1\)，取未平均的球算子
\[
(A_qf)(g)=\int_D f(gr)\,dr
=\sum_{rK\in D/K}f(gr).
\tag{0.6}
\]
规范诱导采用
\[
f(bg)=\delta_B^{1/2}(b)\chi(b)f(g),\qquad
(R(s)f)(g)=f(gs),\qquad z=\chi(a)\ne0,
\tag{0.7}
\]
其中 \(\chi\) 是平凡于 \(T\cap K\) 的非分歧特征，平凡延拓到 \(N\)。其球向量上的特征值为
\[
\boxed{\lambda_A(z)=q^2(z+z^{-1})+(q-1).}
\tag{0.8}
\]
这里的 \(z\) 已是**标准基变换到 \(\mathrm{GL}_3(E)\) 后**的两个互逆参数之一；完整参数为 \((z,1,z^{-1})\)，不是 \((z^2,1,z^{-2})\)。

若记 \(\tau_{\rm std}=z+1+z^{-1}\)，则
\[
\boxed{\lambda_A=Q\tau_{\rm std}-(Q-q+1),\qquad
\tau_{\rm std}=\frac{\lambda_A+q^2-q+1}{q^2}.}
\tag{0.9}
\]
以上计数与特征值在 \(q=2\) 时分别为
\[
(1,1,16),\qquad |D/K|=18,\qquad
\lambda_A(z)=4(z+z^{-1})+1.
\tag{0.10}
\]
这些结论由下面的格与根群计算直接证明，**不使用整棵 Bruhat–Tits 树的模型**。

---

## 1. 从上次分类保留的精确输入

对 \(L=r\Lambda\)，\(r\in D\)，有
\[
\pi\Lambda\subset L\subset\pi^{-1}\Lambda,
\qquad L=L^\#,
\qquad \operatorname{ediv}_\Lambda(L)=(-1,0,1).
\tag{1.1}
\]
正确的一阶线是
\[
\lambda_L=\frac{\pi L+\pi\Lambda}{\pi\Lambda}
\subset\Lambda/\pi\Lambda.
\tag{1.2}
\]
它来自 \((L+\Lambda)/\Lambda\) 经乘 \(\pi\) 的识别。原式
\((\pi L+\Lambda)/\Lambda\) 恒为零，不能使用。

对每条剩余各向同性线 \(\lambda\)，固定归一化生成向量 \(\widetilde v_\lambda\) 及提升 \(v_0\in\Lambda\)，并置
\[
H_\lambda=\{w\in\Lambda:\widetilde w\in\lambda^\perp\},
\qquad
c_\lambda=\frac{\langle v_0,v_0\rangle}{\pi}\bmod\pi\in k_0.
\tag{1.3}
\]
完整标签为
\[
\mathcal P=\coprod_{\lambda\ {\mathrm{isotropic}}}
\{t\in k:\operatorname{tr}_{k/k_0}(t)=-c_\lambda\}.
\tag{1.4}
\]
标签对应的格为
\[
L(\lambda,t)=H_\lambda+O\pi^{-1}(v_0+\pi y),
\qquad t=\langle\widetilde v_\lambda,\widetilde y\rangle_k.
\tag{1.5}
\]
其关键性质是
\[
L(\lambda,t)\cap\Lambda=H_\lambda,
\quad
L(v_0+\pi y)=L(v_0+\pi y')
\iff y-y'\in H_\lambda
\iff t=t'.
\tag{1.6}
\]
一阶各向同性线共有 \(q^3+1\) 条，每条线上有 \(q\) 个标签。

### 引理 L1：标签接口及其依赖

**假设：** 上述局部域、整 Witt 基和格。  
**结论：** \(D/K\to\mathcal P\)，\(rK\mapsto r\Lambda\mapsto(\lambda,t)\)，是双射。  
**依赖：** DVR elementary divisors、整迹满射、显式整 Witt 基；不需要楼树。

**核对证明。** 自对偶性给出 \(L\cap\Lambda\subset H_\lambda\)，两个格在 \(\Lambda\) 中的余商长度都为 1，故相等。展开
\[
\langle v_0+\pi y,v_0+\pi y\rangle
=\langle v_0,v_0\rangle
+\pi\operatorname{Tr}_{E/F}\langle v_0,y\rangle
+\pi^2\langle y,y\rangle
\tag{1.7}
\]
得到 (1.4)。该条件保证 (1.5) 整；两个交商都长 1，故其 Gram 行列式为单位，格自对偶。(1.6) 由两个生成元之差属于 \(L\cap\Lambda\) 得到。

覆盖酉双陪集不能只靠 \(\mathrm{GL}_3\) 的 Smith 标准形。可直接写出整 Witt 基：剩余线为
\[
k(1,b,c),\quad c+\bar c+b\bar b=0,
\qquad\text{或 }ke_3.
\]
有限图取提升 \(B,C\)，令 \(s=(C+\bar C+B\bar B)/\pi\)，选择
\(T\bmod\pi=t\)、\(\operatorname{Tr}(T)=-s\)。这种精确提升由整迹满射给出。置 \(D_0=C+\pi T\)，则
\[
k_{b,c,t}=\begin{pmatrix}0&0&1\\0&1&B\\1&-\bar B&D_0\end{pmatrix}\in K,
\qquad L(\lambda,t)=k_{b,c,t}a\Lambda.
\tag{1.8}
\]
无穷图取 \(T\equiv t\)、\(\operatorname{Tr}(T)=0\)，用
\[
k_{\infty,t}=\begin{pmatrix}1&0&\pi T\\0&1&0\\0&0&1\end{pmatrix}\in K.
\tag{1.9}
\]
各式直接验算即可。因此自对偶格的相对指数 \((-1,0,1)\) 确实等价于属于 \(D\) 的格轨道。迹纤维大小为 \(q\)；有限图有 \(q^2q=q^3\) 条线，另有无穷线。∎

**已证：** 标签、目标自对偶格、\(D/K\) 之间的等价，由 (1.7)–(1.9) 证明。

**若省略显式基则需要外部定理：** 从 \(\mathrm{GL}_3(O)\) 的相对指数升级为酉群的 \(K\)-双陪集，需要合适的 Cartan/同时 Witt 基定理。本文不作这一省略。

---

## 2. 整 Witt 基、Iwasawa 分解与剩余特征 2

### 引理 L2：本原各向同性向量的整 Witt 完成

**假设：** \(x\in\Lambda\) 本原，\(\langle x,x\rangle=0\)。  
**结论：** 有 \(k_x\in K\) 使 \(k_xe_1=x\)；特别地 \(K\) 在各向同性 \(E\)-直线上传递，且对稳定 \(Ee_1\) 的 \(B\)，有 \(G=BK\)。  
**依赖：** 自对偶性、整迹及单位范数满射。

**证明。** 由自对偶和本原性，取 \(y\in\Lambda\) 使 \(\langle x,y\rangle=1\)。选 \(\alpha\in O\) 使
\(\operatorname{Tr}(\alpha)=\langle y,y\rangle\)，则
\[
y'=y-\alpha x,\qquad
\langle y',y'\rangle=0,\qquad \langle x,y'\rangle=1.
\]
这里不是减去“范数的一半”。\(Ox\oplus Oy'\) 是整的非退化直和因子，其正交补秩一且单位范数。利用 \(N:O^\times\to R^\times\) 满射将补向量归一化，得到 Gram 矩阵为 \(J\) 的基 \((x,z,y')\)。

迹满射的直接理由是 \(u\mapsto u+u^q\) 为非零 \(k_0\)-线性映射；提升一个迹为 1 的剩余元素再除以其单位迹，就得到 \(\eta\in O\) 满足 \(\operatorname{Tr}(\eta)=1\)。单位范数满射由有限域范数满射和
\[
N(1+\pi^j u)=1+\pi^j\operatorname{Tr}(u)+\pi^{2j}N(u),\qquad j\ge1,
\]
逐阶修正、完备取极限得到。上述论证在等特征 2 也成立。

任意 \(g^{-1}Ee_1\) 有本原生成元。由传递性选 \(k\in K\)，使 \(k^{-1}Ee_1=g^{-1}Ee_1\)，则 \(gk^{-1}\in B\)，所以 \(g\in BK\)。∎

在高度计数中，用 \(L\mapsto k_x^{-1}L\) 可将任意 \(x\) 化为 \(e_1\)；此变换置换 \(D/K\)。实际计算任意给定 \(x\) 则无需真的换基，下面的有限环公式直接适用。

### 引理 L3：三维非退化 Hermitian 空间中不同各向同性线不正交

**假设：** \(V\) 是域 \(k\) 上三维非退化 Hermitian 空间，\(\lambda,\mu\) 为各向同性线。  
**结论：** \(\mu\subset\lambda^\perp\iff\mu=\lambda\)。  
**依赖：** 非退化性与维数公式；无特征限制。

**证明。** 若两条不同的线正交，它们张成二维全各向同性空间 \(W\)，于是 \(W\subset W^\perp\)。但 \(\dim W^\perp=1\)，矛盾。∎

---

## 3. 完全由标签得到三种高度的计数

置 \(\mu=k\widetilde x\)。因为 \(x\) 本原，\(\Lambda\cap Ex=Ox\)。由 (1.1)，任意目标格的高度只能为 \(-1,0,1\)。

### 引理 L4：标签高度公式

**假设：** \(L=L(\lambda,t)\) 为 (1.5) 的目标格。  
**结论：** 若 \(\lambda\ne\mu\)，则 \(h_x(L)=1\)；若 \(\lambda=\mu\)，恰有一个标签 \(t_x\) 给出高度 \(-1\)，其余给出高度 0。  
**依赖：** L1、L3。

**证明。** 若 \(\lambda\ne\mu\)，L3 给出 \(x\notin H_\lambda=L\cap\Lambda\)。但 \(\pi x\in L\)，故高度为 1。

若 \(\lambda=\mu\)，有 \(x\in H_\mu\subset L\)，故高度至多 0。先采用 \(x\) 本身为这条线的参考提升，必要时乘以一个单位来匹配固定归一化；它精确各向同性，故 \(c_\mu=0\)。此时
\[
\pi^{-1}x\in H_\mu+O\pi^{-1}(x+\pi y)
\iff y\in H_\mu
\iff t=0.
\tag{3.1}
\]
因为两个显示的 \(\pi^{-1}\) 生成元之差为 \(y\in\Lambda\)，(1.6) 正好适用。因此恰有一个扩大交格的邻格，其余高度为 0。

为使任意固定标签系统都可执行，取单位 \(u\in O^\times\)，使 \(x_0=ux\) 的剩余向量等于固定的 \(\widetilde v_\mu\)。设
\[
y_x=\frac{x_0-v_0}{\pi},\qquad
 t_x=\langle\widetilde v_\mu,\widetilde y_x\rangle_k.
\tag{3.2}
\]
它满足 \(\operatorname{tr}(t_x)=-c_\mu\)，且
\[
\boxed{h_x(L(\lambda,t))=
\begin{cases}
1,&\lambda\ne\mu,\\
-1,&\lambda=\mu,\ t=t_x,\\
0,&\lambda=\mu,\ t\ne t_x.
\end{cases}}
\tag{3.3}
\]
若改变 \(u\) 而剩余归一化不变，\(x_0\) 的改变是 \(\pi\) 倍 \(Ox\subset H_\mu\)，不改变 \(t_x\)。改变参考提升会同时平移 \(t\) 与 \(t_x\)，所以等式 \(t=t_x\) 不变。∎

### 推论：高度直方图

\(q^3\) 条异于 \(\mu\) 的线各有 \(q\) 个标签，所以高度 1 有 \(q^4\) 个。\(\mu\) 上有 \(q\) 个标签，分别给出 1 个高度 \(-1\) 和 \(q-1\) 个高度 0。于是
\[
\sum_{rK\in D/K}U^{h_x(r)}=U^{-1}+(q-1)+q^4U.
\tag{3.4}
\]
这里没有调用树的顶点度数、测地线、Busemann 函数或路径唯一性。若有人采用相反高度 \(-h_x\)，两端计数应交换。

---

## 4. 存储 \(M/\pi\) 而实际使用其逆：模 \(\pi\)、\(\pi^2\) 的接口

### 引理 L5：整矩阵的高度判据

**假设：** \(M\in M_3(O)\) 原始，\(MM^*=\pi^2I\)；\(x\) 如上。置
\[
g=M/\pi,\qquad r=g^{-1}=M^*/\pi,
\qquad \nu(Mx)=\min_i v_E((Mx)_i),
\]
其中 \(v_E(0)=+\infty\)。  
**结论：** \(g,r\in D\)，\(0\le\nu(Mx)\le2\)，并且
\[
\boxed{h_x((M/\pi)^{-1})=1-\nu(Mx).}
\tag{4.1}
\]
**依赖：** L1 的双陪集识别、DVR elementary divisors。

**证明。** \(M\) 可逆且 \(M^*M=\pi^2I\)。其非负 Smith 指数的多重集在 \(e\mapsto2-e\) 下不变；原始性使最小指数为 0，因此指数为 \((0,1,2)\)。于是 \(g\) 的指数为 \((-1,0,1)\)，由 L1 得 \(g\in D\)。由 \(JaJ=a^{-1}\)，有 \(D^{-1}=D\)。

对任意整数 \(j\)，
\[
\pi^j x\in r\Lambda
\iff g\pi^j x\in\Lambda
\iff \pi^{j-1}Mx\in\Lambda
\iff j\ge1-\nu(Mx).
\tag{4.2}
\]
整性给出 \(\nu\ge0\)。若 \(\nu\ge3\)，则
\(\pi^2x=M^*Mx\in\pi^3\Lambda\)，违背 \(x\) 本原。因此 (4.1) 及界成立。∎

可执行的表为：

| 存储数据中的条件 | 实际代表 \(r=(M/\pi)^{-1}\) 的高度 | 完整右商列表中的次数 |
|---|---:|---:|
| \(Mx\not\equiv0\pmod\pi\) | \(1\) | \(q^4\) |
| \(Mx\equiv0\pmod\pi\)，但 \(Mx\not\equiv0\pmod{\pi^2}\) | \(0\) | \(q-1\) |
| \(Mx\equiv0\pmod{\pi^2}\) | \(-1\) | \(1\) |

若实际代表是 \(g=M/\pi\) 而不是其逆，则必须改用
\[
\boxed{h_x(M/\pi)=1-\nu(M^*x).}
\tag{4.3}
\]
一般不能对固定直线断言 \(h_x(g^{-1})=-h_x(g)\)。

### 4.1 与 \((\lambda,t)\) 标签的精确对应

对实际格 \(L=r\Lambda=(M^*/\pi)\Lambda\)，
\[
\lambda_L=\operatorname{im}(\widetilde{M^*}).
\tag{4.4}
\]
由于剩余形式非退化，
\[
\ker\widetilde M=(\operatorname{im}\widetilde{M^*})^\perp.
\tag{4.5}
\]
由 L3，
\[
Mx\equiv0\pmod\pi
\iff \mu=\lambda_L.
\tag{4.6}
\]
在线相同的这 \(q\) 个标签中，二阶条件
\(Mx\equiv0\pmod{\pi^2}\) 恰好等价于 \(t=t_x\)。这把矩阵接口直接接到了 L4，而不是另作未经证明的高度猜测。

### 4.2 左右商是输入前提，直方图不是覆盖证书

要使 \(r_i=(M_i/\pi)^{-1}\) 枚举 \(D/K\)，必须让保存的 \(M_i/\pi\) 枚举 \(K\backslash D\)。可以按 \(M_i^*\) 的格标签检查；也可以利用
\[
K(M/\pi)=K(N/\pi)
\iff NM^*\equiv0\pmod{\pi^2}.
\tag{4.7}
\]
精确酉条件已知时，长度为 \(q^4+q\) 且左商标签两两不同，就证明不漏不重。

尤其，上次显式右商代表为 \(g_{\lambda,t}=k_{\lambda,t}a\)。若原样保存这些 \(g_{\lambda,t}\)，然后声称其逆又是一组右商代表，就会出错：
\[
g_{\lambda,t}^{-1}K=a^{-1}k_{\lambda,t}^{-1}K=a^{-1}K
\]
全部相同。正确的存储方式是保存 \(g_{\lambda,t}^{-1}\)，实际取逆才恢复原来的右商列表。

高度直方图正确是必要的回归测试，但不是充分的覆盖条件；例如可以在高度 1 的层内重复一个标签、遗漏另一个，而保持次数不变。

---

## 5. 从非分裂 Borel 的幺幂根群计算模函数

以后用 L2 选择整 Witt 基，使固定线为 \(Ee_1\)。上三角 Borel 的对角部分为
\[
T(F)=\{d(s,u)=\operatorname{diag}(s,u,\bar s^{-1}):
 s\in E^\times,\ u\bar u=1\}.
\tag{5.1}
\]
其幺幂部分恰为
\[
n(b,c)=
\begin{pmatrix}
1&-\bar b&c\\
0&1&b\\
0&0&1
\end{pmatrix},
\qquad b,c\in E,\quad c+\bar c+b\bar b=0.
\tag{5.2}
\]
约束由 \(n^*n=I\) 直接得到。乘法为
\[
n(b,c)n(b',c')=n(b+b',c+c'-\bar b b').
\tag{5.3}
\]
这是非交换的三维 \(F\)-幺幂群，不能把它当成三个独立的 \(E\)-坐标。

### 引理 L6：根群 Haar 测度与模函数

**假设：** \(B,N,a\) 采用上述约定。  
**结论：**
\[
\delta_B(d(s,u))=|s|_E^2,
\qquad
\delta_B(a)=q^{-4},\quad
\delta_B(a^{-1})=q^4.
\tag{5.4}
\]
**依赖：** L2 中的迹满射、显式 (5.2)–(5.3)；无 \(1/2\)。

**证明。** 取 \(\eta\in O\) 满足 \(\operatorname{Tr}(\eta)=1\)，令
\(E^0=\ker\operatorname{Tr}_{E/F}\)。将 (5.2) 参数化为
\[
c=-\eta N(b)+w,\qquad (b,w)\in E\times E^0.
\tag{5.5}
\]
群平移在这些坐标下是三角形仿射变换：先平移 \(b\)，再平移 \(w\) 一个依赖于 \(b\) 的项。因此 \(db\,dw\) 是左右 Haar 测度。归一化
\(\operatorname{vol}(O)=\operatorname{vol}(E^0\cap O)=1\)，便有
\(\operatorname{vol}(N\cap K)=1\)。这里 \(E^0\) 的 \(F\)-维数是 1，\(E^0\cap O\) 是秩一 \(R\)-格。

直接共轭给出
\[
a\,n(b,c)\,a^{-1}=n(\pi b,\pi^2c),
\qquad (b,w)\longmapsto(\pi b,\pi^2w).
\tag{5.6}
\]
第一项的测度因子为 \(|\pi|_E=q^{-2}\)，第二项为
\(|\pi^2|_F=q^{-2}\)，乘积为 \(q^{-4}\)。

一般 \(d(s,u)\) 将 \(b\) 变为 \(u\bar s b\)，将 \(c,w\) 变为 \(N(s)c,N(s)w\)。两个因子都是 \(|s|_E\)，所以得到 (5.4)。∎

**根重数核对。** 相对根为 \(\alpha,2\alpha\)，对应的 \(F\)-维数分别是 2、1。\(a\) 在两者上分别缩放 \(\pi\)、\(\pi^2\)，故指数为 \(2+2=4\)。只算短根会漏掉一半指数。

**特征 2 核对。** 在等特征 2 时，\(E^0=F\)，但 \(E/F\) 的迹仍满射，(5.5) 仍然是合法坐标。本文既未使用 \(c=-N(b)/2+w\)，也未用指数映射、Baker–Campbell–Hausdorff 或除以 2 的 Lie 代数参数化。

**正负约定。** 对同一个 \(a\)，下三角 Borel 有 \(\delta_{B^-}(a)=q^4\)。有些文献将“群的模函数”定义为本文共轭测度因子的倒数；本文始终以 \(d(bnb^{-1})=\delta_B(b)dn\) 为准。Satake 原文的 (4.3) 与这个定义一致，见 [S]。

---

## 6. 规范诱导、右平移及球算子

### 引理 L7：高度就是 Iwasawa 对角指数

**假设：** \(x=e_1\)，\(r=bk\) 为 L2 的 Iwasawa 分解，\(b\) 的对角部分为 \(d(s,u)\)。  
**结论：**
\[
h_x(r)=v_E(s),\qquad
\delta_B^{1/2}(b)=q^{-2h_x(r)},\qquad
\chi(b)=z^{h_x(r)}.
\tag{6.1}
\]
**依赖：** L2、L6、非分歧特征的定义。

**证明。** \(b\) 保存 \(Ee_1\) 且 \(be_1=se_1\)，故
\[
b\Lambda\cap Ee_1=b(\Lambda\cap Ee_1)=sOe_1.
\]
又 \(T/(T\cap K)\simeq\mathbb Z\)，由 \(v_E(s)\) 给出同构，\(a\) 是正生成元。其余由 L6 得到。∎

规范诱导 \(I_B^G(\chi)\) 在本文的函数模型中定义为
\[
f(bg)=\delta_B^{1/2}(b)\chi(b)f(g),
\qquad (R(s)f)(g)=f(gs).
\tag{6.2}
\]
令 \(f_z\) 为 \(f_z(1)=1\) 的右 \(K\)-不变向量。\(G=BK\) 及 \(\chi|_{T\cap K}=1\) 证明其存在、良定义和唯一。L7 给出
\[
\boxed{f_z(r)=(q^{-2}z)^{h_x(r)}.}
\tag{6.3}
\]
因此 \(\delta_B^{1/2}\) 是**规范诱导的定义及模函数计算**带入的，不是事后为了让两端系数相同而猜的。

### 引理 L8：球向量特征值与 Satake 系数

**假设：** \(A_q=\mathbf1_D\)、\(\operatorname{vol}(K)=1\)，以及 (6.2)。  
**结论：**
\[
A_q f_z=\bigl(q^2(z+z^{-1})+(q-1)\bigr)f_z.
\tag{6.4}
\]
**依赖：** L4、L7。

**证明。** \(A_q f_z\) 仍右 \(K\)-不变，因而是 \(f_z\) 的倍数。每个右陪集体积为 1，在单位元处求值：
\[
\begin{aligned}
(A_q f_z)(1)
&=\sum_{rK\in D/K}(q^{-2}z)^{h_x(r)}\\
&=(q^{-2}z)^{-1}+(q-1)+q^4(q^{-2}z)\\
&=q^2z^{-1}+(q-1)+q^2z.
\end{aligned}
\tag{6.5}
\]
即使主级数在特殊 \(z\) 处可约，这个一维球向量计算仍成立。对具有此规范 Satake 参数的球形不可约表示，得到同一特征值。∎

### 6.1 直接核对 Satake 积分中的正负半次幂

令 \(X\) 为代表 \(a\) 的形式变量，\(dn\) 满足 \(\operatorname{vol}(N\cap K)=1\)。采用
\[
\mathcal S(f)(a^j)
=\delta_B^{1/2}(a^j)\int_N f(a^jn)\,dn
=\delta_B^{-1/2}(a^j)\int_N f(na^j)\,dn.
\tag{6.6}
\]
两式由 \(n\mapsto a^jna^{-j}\) 换元相等。**交换 \(a^j\) 与 \(n\) 的次序时，半次幂的符号也随之改变。**

若高度 \(j\) 的右陪集数为 \(n_j\)，则每个这样的陪集在参数空间 \(N\) 中的原像是
\(a^j(N\cap K)a^{-j}\) 的一个陪集，其体积为 \(\delta_B(a^j)\)。于是
\[
\int_N\mathbf1_D(na^j)\,dn=n_j\delta_B(a^j),
\qquad
\mathcal S(\mathbf1_D)(a^j)=n_j\delta_B^{1/2}(a^j).
\tag{6.7}
\]
因此
\[
\boxed{\mathcal S(\mathbf1_D)=q^2(X+X^{-1})+(q-1).}
\tag{6.8}
\]
这与 Satake 原文 §6.1 的 (6.2) 以及 §6.2 的 (6.7) 使用相同的积分次序；见 [S]。

### 6.2 左右模型的转换不能只改一个符号

把 \(f\) 改写成 \(F(g)=f(g^{-1})\)，则
\[
F(gb)=\delta_B^{-1/2}(b)\chi(b)^{-1}F(g),
\qquad (L(s)F)(g)=F(s^{-1}g).
\tag{6.9}
\]
这同时改变等变性所在的一侧、半模特征和特征的逆，且与原来的右平移模型等价。右商求和对应左商求和
\[
\sum_{rK}f(gr)
\quad\longleftrightarrow\quad
\sum_{Ks\in K\backslash D}F(sg^{-1}),\qquad s=r^{-1}.
\tag{6.10}
\]
若改用 \(a^{-1}\) 作为生成元，则 \(z\) 变成 \(z^{-1}\)，模函数变成其倒数。因为 \(D^{-1}=D\) 且 (6.8) 对称，最终特征值不变，但中间高度分配不能省略转换。

### 6.3 三个归一化校验

**未规范诱导。** 若写 \(f(bg)=\psi(b)f(g)\)，令 \(u=\psi(a)\)，则
\[
\lambda_A=u^{-1}+(q-1)+q^4u,
\qquad u=q^{-2}z.
\tag{6.11}
\]
不能把此处的 \(u\) 不经转换就命名为规范 Satake 参数。

**平凡表示。** 常值函数对应 \(\psi=1\)，即 \(\chi=\delta_B^{-1/2}\)、\(z=q^2\)（或其 Weyl 共轭 \(q^{-2}\)）。于是
\[
\lambda_A(q^2)=q^4+q=\operatorname{vol}(D).
\tag{6.12}
\]
\(z=1\) 不是平凡表示的规范参数。

**平均及回返路径。** 平均算子 \(A_q/(q^4+q)\) 的特征值须除以度数。本文的距离二算子不包括回到原顶点的长度二路径；若用全体长度二路径的算子，其与 \(A_q\) 的差是 \((q^3+1)I\)。后一句仅用于和树模型的记号对照，不是本证明的输入。

---

## 7. 标准基变换：为什么恰好是 \((z,1,z^{-1})\)

### 引理 L9：非分裂 Satake 参数的平方在半直积中计算

**假设：** 采用标准、未扭曲的 \(U(3)\to\operatorname{Res}_{E/F}\mathrm{GL}_3\) 基变换，以及 (6.2) 的规范参数。  
**结论：** 基变换后的 \(\mathrm{GL}_3(E)\) 规范 Satake 参数为
\[
S_E\sim\operatorname{diag}(z,1,z^{-1}).
\tag{7.1}
\]
**依赖：** 非分歧 Satake/L-group 参数的标准字典；其后的计算是显式半直积乘法。定义出处为 [M] §2.1，(2.1.1)、(2.1.9)。

**计算。** 对偶群为 \(\widehat G=\mathrm{GL}_3(\mathbb C)\)，非平凡 Galois 元 \(\sigma\) 作用为
\[
\theta(g)=\Phi_3\,{}^tg^{-1}\Phi_3^{-1},\qquad
\Phi_3=\begin{pmatrix}0&0&1\\0&-1&0\\1&0&0\end{pmatrix}.
\tag{7.2}
\]
这里的 \(\Phi_3\) 是保持对偶 pinning 的矩阵，不能与定义原 Hermitian 内积的 \(J\) 混淆。不过它们在对角环面上给出相同的反向取逆作用：
\[
\theta(\operatorname{diag}(s_1,s_2,s_3))
=\operatorname{diag}(s_3^{-1},s_2^{-1},s_1^{-1}).
\]

Frobenius 的像属于 \(\widehat G\rtimes\sigma\)，而不是单独的 \(\widehat G\)。设其对角代表为 \(s\rtimes\sigma\)。对角扭共轭会将 \((s_1,s_2,s_3)\) 变为
\[
(d_1d_3s_1,d_2^2s_2,d_1d_3s_3).
\tag{7.3}
\]
与生成元 \(a\) 对应的不变余特征是 \((1,0,-1)\)，故
\[
z=\chi(a)=s_1/s_3.
\tag{7.4}
\]
可选代表 \(s=\operatorname{diag}(z,1,1)\)。于是
\[
(s\rtimes\sigma)^2=s\theta(s)\rtimes1
=\operatorname{diag}(z,1,z^{-1})\rtimes1.
\tag{7.5}
\]
标准基变换是限制到 \(W_E\) 后取标准三维表示，得到 (7.1)。

若另一作者选 \(s=\operatorname{diag}(w,1,w^{-1})\)，则其平方是
\(\operatorname{diag}(w^2,1,w^{-2})\)，这时
\[
\boxed{z=w^2,\qquad
\lambda_A=q^2(w^2+w^{-2})+(q-1).}
\tag{7.6}
\]
两种写法一致。不能既让 \(z=\chi(a)\)，又在基变换时额外平方一次。

**“标准迹”指什么。** \(\operatorname{tr}(s)\) 一般不是扭共轭不变量；不能把它称作本题的三维标准 Frobenius 迹。正确对象是限制到 \(W_E\) 后 \(s\theta(s)\) 的迹。

**标准与扭曲基变换。** [M] (2.1.9) 中取 \(\kappa=+1\)、\(\chi_+=1\) 才是这里的标准基变换。若使用非平凡的基变换扭曲，三维参数还要乘以该特征在 \(E\) 的 Frobenius 上的值；不能保留“中间参数等于 1”的结论而不说明扭曲。本文不使用这样的扭曲。∎

### 引理 L10：\(q\)、\(Q=q^2\)、\(\mathrm{GL}_3\) Hecke 与标准迹

**假设：** L9，并在 \(\mathrm{GL}_3(E)\) 也将最大紧子群体积设为 1。  
**结论：** 令
\[
T_{E,1}=\mathbf1_{\mathrm{GL}_3(O)\operatorname{diag}(\pi,1,1)\mathrm{GL}_3(O)},
\]
则
\[
\lambda_{T_{E,1}}=Q(z+1+z^{-1}),
\qquad
\mathrm{BC}(T_{E,1})=A_q+(Q-q+1)\mathbf1_K.
\tag{7.7}
\]
**依赖：** L8–L9、下面的 \(\mathrm{GL}_3\) 超平面计数；独立文献核对位置为 [LRZ] (3.4.2) 后的公式及 (3.4.5)–(3.4.6)。

**核对。** \(\mathrm{GL}_3(E)\) 的剩余域有 \(Q\) 个元素，最小余特征 \((1,0,0)\) 的半模权为 \(Q^{(3-1)/2}=Q\)。因此其 Satake 像为 \(Q(\alpha_1+\alpha_2+\alpha_3)\)。代入 \((\alpha_1,\alpha_2,\alpha_3)=(z,1,z^{-1})\)，再与 L8 相减，得到常数 \(Q-q+1\)。

还可不依赖奇剩余特征文献，直接证明这里的 \(\mathrm{GL}_3\) 因子。令 \(k_E=O/\pi O\)，则 \(T_{E,1}\) 的右商格是 \(O^3\) 中指数 \(Q\) 的子格，对应 \(k_E^3\) 的超平面。将超平面的方程按第一个非零系数归一化，三类为
\[
(1,c_2,c_3),\qquad(0,1,c_3),\qquad(0,0,1),
\]
分别有 \(Q^2,Q,1\) 个。其上三角 Iwasawa 对角指数分别为 \((1,0,0),(0,1,0),(0,0,1)\)；相应半模特征分别为 \(Q^{-1},1,Q\)。故规范诱导中的贡献分别为
\[
Q^2 Q^{-1}\alpha_1,\qquad Q\alpha_2,\qquad Q\alpha_3,
\]
总和恰为 \(Q(\alpha_1+\alpha_2+\alpha_3)\)。这个有限域超平面证明在剩余特征 2 同样成立。

对应的规范标准多项式为
\[
P_{\rm std}(X)=\det(1-S_EX)
=(1-X)(1-zX)(1-z^{-1}X)
=1-\tau X+\tau X^2-X^3,
\tag{7.8}
\]
其中
\[
\tau=z+1+z^{-1}=\frac{\lambda_A+q^2-q+1}{q^2}.
\tag{7.9}
\]
在平凡表示上，(7.7) 给出
\((q^4+q)+(q^2-q+1)=q^4+q^2+1=Q^2+Q+1\)，与 \(T_{E,1}\) 的度数一致。∎

---

## 8. 几何/算术 Frobenius 与 Tate 缩放

本节**明确选择**局部互反约定
\[
\operatorname{Art}_E(\pi)=\Phi_E^{\rm geom},\qquad
\Phi_E^{\rm arith}=(\Phi_E^{\rm geom})^{-1}.
\tag{8.1}
\]
若使用 \(\pi\mapsto\Phi_E^{\rm arith}\) 的另一种局部 Langlands 约定，相应参数必须整体取逆。不能只改 Frobenius 名称而不改参数。

### 引理 L11：Frobenius 与缩放字典

**假设：** 几何 Frobenius 上的三维规范参数定义为 L9 的 \(S_E\)。若使用 \(\ell\)-进表示，假设 \(\ell\ne\operatorname{char}k_0\)，并用固定的系数比较同构理解这些参数。  
**结论：** 下表成立。  
**依赖：** 无分歧扩张的剩余次数为 2、逆元关系和 Tate 扭曲定义；没有全局自守性输入。

| 对象 | 在本文件约定下的值 |
|---|---|
| \(F\) 的剩余域大小 | \(q\) |
| \(E\) 的剩余域大小 | \(Q=q^2\) |
| 兼容 Frobenius 的关系 | \(\Phi_E^{\rm geom}=(\Phi_F^{\rm geom})^2\)，在未分歧商中；算术版本同样平方 |
| \(\rho\) 的几何规范参数 | \((z,1,z^{-1})\) |
| 同一 \(\rho\) 的算术参数 | \((z^{-1},1,z)\) |
| 两种 Frobenius 的规范标准迹 | 都是 \(z+1+z^{-1}\)，因为本题参数互逆对称 |
| \(\chi_\ell(\Phi_E^{\rm geom})\) | \(Q^{-1}\) |
| \(\chi_\ell(\Phi_E^{\rm arith})\) | \(Q\) |
| \(\rho(-m)=\rho\otimes\chi_\ell^{-m}\) 的几何参数 | \(Q^m(z,1,z^{-1})\) |
| 同一 \(\rho(-m)\) 的算术参数 | \(Q^{-m}(z^{-1},1,z)\) |
| 采用几何、秩三代数化缩放 \(m=1\) | \((Qz,Q,Qz^{-1})\)，迹为 \(Q\tau=\lambda_A+Q-q+1\) |

**说明。** \(\rho\) 在这里首先表示所选规范参数对应的未分歧三维 Weil 参数，不是从任何未注明的全局 Galois 表示自动继承的记号。若要把它解释为连续的 \(\ell\)-进 Galois 表示，必须另有这种表示及相应兼容性，不能仅凭任意复数 Satake 参数就断言存在。若外部对象带有 Tate 扭曲，必须先核对其 Frobenius 特征值属于表中哪一行。

虽然本题规范迹在几何/算术互换后碰巧不变，**缩放后的迹并不保持相同的 \(Q\) 次幂**。例如几何代数化迹为 \(Q\tau\)，同一扭曲表示的算术迹为 \(Q^{-1}\tau\)。

若全局情形中 \(F=\mathbb Q_p\)，则 \(q=p\)；若 \(F/\mathbb Q_p\) 有剩余次数 \(f\)，则 \(q=p^f\)。不能在后一情形中把公式里的 \(q\) 替换成 \(p\)。

本节只需 Frobenius 的代数定义；没有把 Mok 的全套特征零局部分类定理未经说明地推广到等特征 2。等特征 2 下的局部 Hecke 公式与非分歧 L-group 参数计算，已分别由 L1–L9 的直接计算成立。

---

## 9. 对 Mok–Zheng §6.1 的定点核查

核对的是公开版本 [MZ] **Hexagon 2611.00998v1**，页面提交日期 **2026-11-24**，PDF 署期 **2026-11-23**，**§6.1，印刷 p.8**。已核看 PDF 页面图像；下列只是该节的局部归一化核验，不是对论文全局结论的认证。

该节的高度次数、球特征值和整数目标，与 (0.4)、(0.8) 及下面的恒等式一致。其“squared parameter”应解读为 (7.5) 的 **L-group 半直积平方**。若先把 \(z\) 定义为 \(\chi(a)\)，标准基变换后的参数已经是 \((z,1,z^{-1})\)。

### 引理 L12：整数目标中的平移常数

**假设：** 几何 Frobenius 的规范三维迹为 \(\tau\)，目标迹为
\[
\tau_{\rm target}=1+Q^e+Q^{-e},\qquad e\ge1,
\]
且 \(\lambda_A\) 与 \(\tau\) 按 (0.9) 对应。  
**结论：**
\[
\boxed{
Q^e(\tau_{\rm target}-\tau)
=\bigl(q^{4e}+(q-1)q^{2e-2}+1\bigr)
-q^{2e-2}\lambda_A.
}
\tag{9.1}
\]
**依赖：** L10 和代数展开。

**证明。** 由 \(\tau=(\lambda_A+Q-q+1)/Q\)，
\[
\begin{aligned}
Q^e(1+Q^e+Q^{-e}-\tau)
&=Q^{2e}+Q^e+1-Q^{e-1}\lambda_A-Q^{e-1}(Q-q+1)\\
&=Q^{2e}+1+(q-1)Q^{e-1}-Q^{e-1}\lambda_A.
\end{aligned}
\]
代入 \(Q=q^2\) 即得。∎

因此，该节的矩阵
\[
u_q^{-}I-q^{2e-2}A_q,
\qquad
u_q^{-}=q^{4e}+(q-1)q^{2e-2}+1
\tag{9.2}
\]
在上述规范下正确。这里沿用原文上标 \(-\)：它标记负特征空间上的测试目标，不表示取负或取逆；同一常数平移适用于整个球空间。对系数素数 \(\ell\nmid q\)，(9.1) 中的 \(Q^e\) 是 \(\ell\)-进单位，因此零性或非单位性检测的相应转换没有额外的 \(\ell\)-因子。

**明确的接口边界。** 本文没有读取或验证该论文引用的 `FrobEig`、`algSat` 程序实现，也没有证明某个全局 Galois 表示的存在、标准基变换的全局出现、或其局部–整体兼容性。要把 (9.2) 用到具体全局对象，仍须证明那个对象的几何 Frobenius 迹正是表中规范的 \(\tau\)，并确认实际保存的矩阵按 §4 枚举了正确方向的陪集。局部恒等式本身没有留下未证的树模型或剩余特征 2 环节。

§6.1 后半的正负特征空间分解不改变本地 Satake 多项式；它是否覆盖特定全局见证，是另一项全局论证，本次没有将其当作局部公式的前提或结论。

---

## 10. \(q=2\) 的专项核验

选择 \(x=e_1\)。在 \(k=\mathbb F_4\) 中，
\[
\ker\operatorname{tr}_{\mathbb F_4/\mathbb F_2}=\{0,1\}.
\]
对 \(\mu=ke_1\) 取精确提升 \(v_0=e_1\)，故 \(c_\mu=0\)、\(t_x=0\)。两个标签为
\[
(\mu,0):h=-1,\qquad (\mu,1):h=0.
\]
另外八条各向同性线各给两个高度 1 的格，共 16 个。

在混合特征算例 \(F=\mathbb Q_2\)、\(E=\mathbb Q_2(\omega)\)、\(\omega^2+\omega+1=0\) 中，
\[
\theta=1+2\omega,
\qquad \operatorname{Tr}(\theta)=0,
\qquad \theta\equiv1\pmod2.
\]
于是两条特殊格可写为
\[
\begin{aligned}
H&=Oe_1\oplus Oe_2\oplus O\,2e_3,\\
L_{-1}&=H+O\,2^{-1}e_1,\\
L_0&=H+O(2^{-1}e_1+\theta e_3).
\end{aligned}
\tag{10.1}
\]
第二条不是第一条：两生成元之差 \(\theta e_3\notin H\)。这也直接显示 \(q-1=1\) 的中间项不能丢。

其余归一化为
\[
\delta_B(a)=\frac1{16},\quad \delta_B^{1/2}(a)=\frac14,
\quad \lambda_A(z)=4z+1+4z^{-1},\quad
\lambda_A=4\tau-3.
\tag{10.2}
\]
平凡表示对应 \(z=4\) 或 \(1/4\)，特征值为 18；\(z=1\) 的特征值为 9，但这不是陪集度数。标准 \(\mathrm{GL}_3(E)\) 算子的度数为 21，基变换关系是 \(\mathrm{BC}(T_{E,1})=A_2+3I\)，同样核对正确。

### 本次执行的有限精确回归测试

在上一份文件附录的 \(\mathbb Z[\omega]\) 精确矩阵算术上，本次重新检验了全部 18 个分子的
\(MM^*=M^*M=4I\) 以及模 4 陪集标签。保存分子取上一份**右商分子的伴随**，使实际取逆后恢复右商代表。

再取 \(e_1,e_3\) 以及 18 个代表中的精确各向同性第三列，共 20 个测试输入（不声称它们代表 20 条不同直线），逐一计算 §4 的 \(1-\nu(Mx)\)。每次得到
\[
\#(h=-1,h=0,h=1)=(1,1,16).
\]
作为方向负测试，若直接把上一份右商列表取逆并误当作新的右商列表，对 \(x=e_1\) 会得到 18 次 \(h=-1\)，恰好暴露 §4.2 的错误。

这些测试使用整数对的精确运算和模 4 运算，不使用浮点数；它们是例子的核验，不代替对所有 \(q\) 与等特征 2 的证明。

---

## 11. 可复用引理清单与依赖

| 引理 | 假设摘要 | 结论摘要 | 依赖 |
|---|---|---|---|
| L1 | 无分歧二次扩张、整 Witt 格 | 标签与 \(D/K\) 双射，度数 \(q^4+q\) | 迹、格行列式、显式 Witt 基 |
| L2 | 本原精确各向同性向量 | 整 Witt 完成、\(G=BK\) | 整迹与单位范数满射 |
| L3 | 三维非退化剩余 Hermitian 空间 | 两条不同各向同性线不正交 | 维数公式 |
| L4 | L1 的标签及固定 \(x\) | 高度次数 \(1,q-1,q^4\)，异常标签 \(t_x\) | L1、L3 |
| L5 | 原始整矩阵、精确 \(MM^*=\pi^2I\) | 逆代表高度由 \(Mx\bmod\pi^2\) 决定 | DVR 指数、L1 |
| L6 | 上三角 Borel、给定 \(a\) | \(\delta_B(a)=q^{-4}\) | 显式非分裂根群、迹坐标 |
| L7 | \(G=BK\)、非分歧 \(\chi\) | \(f_z(r)=(q^{-2}z)^{h(r)}\) | L2、L6 |
| L8 | 未平均球算子、\(\operatorname{vol}(K)=1\) | \(q^2(z+z^{-1})+q-1\) | L4、L7 |
| L9 | 标准非分歧 L-group 字典、无额外扭曲 | 基变换参数 \((z,1,z^{-1})\) | [M] 的定义；显式半直积平方 |
| L10 | 规范 \(\mathrm{GL}_3(E)\) Satake | \(\lambda_A=Q\tau-(Q-q+1)\) | L8–L9、超平面计数；[LRZ] 独立核对 |
| L11 | 明确几何互反与 Tate 约定 | Frobenius、\(Q\) 次幂转换表 | 定义与剩余次数 2 |
| L12 | 规范目标迹 \(1+Q^e+Q^{-e}\) | [MZ] 整数平移目标 | L10、代数展开 |

可形式化的有限部分只有 \(O/\pi^2O\)、剩余 Hermitian 空间、标签的迹纤维、\(Mx\) 的两层零检测、以及有限求和恒等式。局部域接口是整迹/范数提升、格分类和 Haar 共轭缩放。无论后续采用哪种证明助理，都应把“保存的矩阵是左商还是右商代表”作为显式类型或假设，而不是注释。

---

## 12. 原始文献、精确定位与适用范围

以下均给可公开读取的原论文或作者版本；没有将转述网页当作数学证明来源。PDF 页码均为所链接文件的**印刷页码**。本次已用页面图像核对核心显示公式。

### [S] Satake：模特征与 Satake 积分的原始来源

Ichirō Satake, *Theory of spherical functions on reductive algebraic groups over p-adic fields*, Publications Mathématiques de l’IHÉS **18** (1963), 5–69.

[原文 PDF](https://www.numdam.org/item/PMIHES_1963__18__5_0.pdf)

准确位置：**§4.1，(4.3)，p.19** 定义 \(d(hnh^{-1})=\delta(h)dn\)；**§5.3，(5.5)、(5.7)，p.24** 使用右侧等变、左平移模型；**§6.1，(6.2)–(6.3)，p.27** 定义规范 Satake 积分；**§6.2，(6.7)，p.28** 给出双陪集的积分系数。

索引/模型转换：该文的最大紧子群 \(U\) 是本文的 \(K\)，其 \(H\) 是本文环面 \(T\)；由取逆变换 (6.9) 接到本文左侧等变、右平移模型。本文只核对这些定义，不以该文的整体假设替代等特征 2 的直接证明。

### [LRZ] Li–Rapoport–Zhang：基变换与显式常数的独立核对

Chao Li, Michael Rapoport, Wei Zhang, *Arithmetic fundamental lemma for the spherical Hecke algebra*, manuscripta mathematica **175** (2024), 1–51.

[期刊全文](https://link.springer.com/article/10.1007/s00229-024-01572-0)；[PDF](https://link.springer.com/content/pdf/10.1007/s00229-024-01572-0.pdf)

准确位置：**§3.4，(3.4.2) 后，p.11** 的 \(\mathrm{GL}_n\) 最小余特征公式；**(3.4.3)–(3.4.6)，pp.11–12** 的酉 Satake 与标准基变换；**(3.4.5)，p.11** 的参数约束；**(3.5.1)，p.12** 定义双陪集函数 \(f^{[t]}\)（本题 \(n=3,t=2\) 时即 \(\mathbf1_{KaK}\)）；**Example 3.5.1，p.13** 的显式变换。

符号转换：该文的 \(F/F_0\) 是本文的 \(E/F\)，其 \(q\) 是本文 \(q\)，其 \(q_F\) 是本文 \(Q=q^2\)。代入 \(n=3\)、\(\mathfrak s_1=z+z^{-1}\)，例中公式化为
\[
-[3]_{-q}+q^2(\mathfrak s_1+1)
=-(q^2-q+1)+q^2(z+z^{-1}+1)
=q^2(z+z^{-1})+q-1.
\]

**范围限制：** 该论文的整体设定为奇剩余特征。本文件对 \(q=2\) 的结论来自 L1–L8 的直接证明，不把该论文的定理原样外推到 2。

### [M] Mok：L-group、标准基变换及平方的定义

Chung Pang Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5（2013-06-22）；后刊于 Memoirs of the AMS **235** (2015), no.1108。

[作者 arXiv v5](https://arxiv.org/abs/1206.0882v5)；[PDF](https://arxiv.org/pdf/1206.0882v5)

准确位置（**作者 v5 页码**）：**(1.0.2)、(2.1.1)，p.6** 定义 \(\Phi_N\) 与对偶作用；**§2.1，p.7** 描述 \(\mathrm{GL}_N(\mathbb C)\rtimes W_F\)；**(2.1.9)，p.9** 定义基变换嵌入，其后明确 \(\kappa=+1,\chi_+=1\) 为 standard base change。

本文引用的是这些定义，并独立计算 (7.3)–(7.5)；没有援引全部端窥分类来证明本题的邻格计数。

### [MZ] Mok–Zheng：本次指定的核对对象

Chung Pang Mok and Huimin Zheng, *Vanishing of \(K_{4m}(\mathbb Z)\) through degree 120*，公开页面/检索标题亦作 *Vanishing of algebraic K-groups through degree 120*。

[版本记录](https://hexagonmath.org/2611.00998)；[固定 v1 PDF](https://hexagonmath.org/pdf/2611.00998v1)

准确位置：**§6.1，p.8**，球算子与整数目标的未编号显示公式；相关几何归一化说明见 **§4，公式 (3)，p.5**。版本记录为 2026-11-24，PDF 署期为 2026-11-23。

本文件的审计结论限于：在 §0 和 §8 明确的约定与接口假设下，该节的局部 Satake 公式及其整数平移常数正确。没有由此认证该文其余全局论证或计算实现。

---

## 13. 最终使用清单

期望式
\[
q^2(z+z^{-1})+(q-1)
\]
在本文约定下成立：使用超特殊 \(K\)；使用单个距离二双陪集的特征函数而非平均或含回返路径的算子；\(\operatorname{vol}(K)=1\)；\(z=\chi(a)\) 来自 (6.2) 的规范诱导。若还要将 \(z\) 解释为 \(\mathrm{GL}_3(E)\) 的标准参数之一，基变换须采用本文的标准、无额外特征扭曲的版本。

对于保存分子 \(M\) 而作用代表为 \((M/\pi)^{-1}\) 的实现，必须另外确认保存列表是**左商**列表。随后高度检查依次为
\[
Mx\bmod\pi\ne0\Rightarrow h=1;\qquad
Mx\bmod\pi=0,\ Mx\bmod\pi^2\ne0\Rightarrow h=0;\qquad
Mx\bmod\pi^2=0\Rightarrow h=-1.
\]
最后的标准迹转换不是 \(\lambda_A/q^2\)，而是
\[
\boxed{\operatorname{tr}_{\rm std}(\Phi_E^{\rm geom})
=\frac{\lambda_A+q^2-q+1}{q^2}.}
\]
这三项——陪集方向、规范半模特征、以及标准迹的常数平移——是本题中最容易被表面对称的最终公式掩盖的错误来源。
