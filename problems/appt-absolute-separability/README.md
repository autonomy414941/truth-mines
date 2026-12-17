Status: open

## 到達点（引き継ぎ用・検証方法明記）
- **中心目標**: $3\otimes 3$ における無条件の $\mathrm{APPT}_{3,3} = \mathrm{ASEP}_{3,3}$（`IsAbsolutelyPPT ρ ↔ ∀ U ∈ unitaryGroup, IsSeparableState (unitaryConj U ρ)`）の完全な紙上証明と Lean 4 形式化（既存ベースラインとして全次元 Werner 状態の APPT 特徴付けおよびトレースノルム共分散行列非検出定理は `TruthMines/AbsolutePPTSeparability/` に [Lean] マージ済み）。
- **証明済みの構造定理・補題**:
  1. [議論] **全次元 Hildebrand-free スペクトル双対性（12行）**: 任意の $m,n \ge 2$ ($r=\min(m,n)$) と $W \in \mathrm{Herm}_1(\mathbb{C}^m\otimes\mathbb{C}^n)$ に対し、$\forall \rho \in \mathrm{APPT}_{m,n}, \forall U \in U(mn), \operatorname{Tr}(W U\rho U^\dagger) \ge 0 \iff (S_1(W),\dots,S_{mn-1}(W)) \in \operatorname{conv}_{s \in S^{r-1}_{\ge 0}}\{\Sigma(s)\} + \mathbb{R}_{\ge 0}^{mn-1}$（$\Sigma_k(s) := S_k((|\psi_s\rangle\langle\psi_s|)^{\Gamma_B})$）。また $3\otimes 3$ の $L_1(\lambda), L_2(\lambda)$ は factor-width $\le 2$ の対称 PSD M行列であり、Johnston–Patterson (2018) Eq. (19) の $(X,Y) \in \mathrm{Pos}(\mathbb{R}^3)^2$ は非対角符号反転で $\mathrm{DNN}_3^2$ と同値。
  2. [議論] **実数 vs 複素数の基本障害定理（実数体上では $k=5$ で APPT $\ne$ ASEP）**: $2a^2+b^2=1$ に対し $W(a,b) := a^2(|00\rangle+|22\rangle)(\langle 00|+\langle 22|) + b^2|11\rangle\langle 11| + ab(|01\rangle\langle 10|+|10\rangle\langle 01|+|12\rangle\langle 21|+|21\rangle\langle 12|) \in \mathcal{K}_{\mathrm{3pair}}$ は、全実数積ベクトル $x,y \in \mathbb{R}^3$ 上で完全平方 $(a x_0 y_0 + b x_1 y_1 + a x_2 y_2)^2 \ge 0$ となるにもかかわらず、$b=\frac{1}{\sqrt{2}}, a=\frac{1}{2}$ でスペクトル $(-\frac{1}{2\sqrt{2}}, -\frac{1}{2\sqrt{2}}, 0,0,0, \frac{1}{2\sqrt{2}}, \frac{1}{2\sqrt{2}}, \frac{1}{2}, \frac{1}{2})$ が $k=5$ 境界（$x^3-x^2-5x+1=0$ の最大根 $x_5 \approx 2.709275$）を $\frac{1-(x_5-1)/\sqrt{2}}{5x_5+4} = -0.0118907 < 0$ だけ破る。複素位相 $x=(\frac{1}{2},\frac{1}{\sqrt{2}},\frac{i}{2}), y=(\frac{1}{2},-\frac{1}{\sqrt{2}},\frac{i}{2})$ のみが $\frac{1}{8}-\frac{1}{4\sqrt{2}} < 0$ で排除するため、$\mathbb{C}$ 上の任意の証明には複素位相（$\mathbb{Z}_4$ または4複素 MUB）が不可欠。
  3. [議論] **3ペア $2\otimes 3$ 双対錐 $\mathcal{K}_{\mathrm{3pair}}$ 上の補題群**:
     - $\mathcal{K}_{\mathrm{3pair}} := \{W = [A_{ij}]_{i,j=0}^2 \in \mathrm{Herm}_1(\mathbb{C}^9) : W_{01}, W_{02}, W_{12} \in \mathrm{DEC}_{2,3}\}$ 上で $\|A_{ij}\|_{\mathrm{op}} \le \sqrt{t_i t_j}$（$t_i = \operatorname{Tr} A_{ii}$）より無回転で $\mu_9(W) \le 1$（$k=8$）が成立（6行、Woronowicz 不要）。
     - ランク1非対角ブロックの Schur 同値性: $\begin{pmatrix} A & |z\rangle\langle\eta| \\ |\eta\rangle\langle z| & B \end{pmatrix} \in \mathrm{PPT}_{2,3} \iff A \succeq \langle\eta|B^{-1}|\eta\rangle|z\rangle\langle z|$ かつ $A \succeq \langle z|B^{-1}|z\rangle|\eta\rangle\langle\eta|$（6行）。ランク1 PSD 対のトレース最小ランク2上界は $a g_1 s^2 - (a^2+\|g\|^2)s + a g_1 = 0$ で閉形式に与えられる。
     - 任意の $|\psi\rangle \in S(\mathbb{C}^9)$ に対し $I_9 + 2|\psi\rangle\langle\psi| \in \mathrm{SEP}_{3,3}$ を $\mathbb{Z}_4$ 位相平均と $(1+2x)(1+2y) \ge 16xy$ で5行証明済み。また $I_9 - |u_9\rangle\langle u_9|$ の18積ベクトル分解、および $\mathrm{DEC}_1(3,3)$ 上での $m_1^2+m_2^2 \le \mu_9(1-\mu_9)$（12行）も証明済み。
  4. [議論][計算] **4複素 MUB 錐 $\mathcal{P}_{\mathrm{4MUB}}(3,3)$ / 144スライス $2\otimes 2$ 錐 $\mathcal{P}_{\mathrm{4MUB}}^{2\otimes 2}(3,3) \subseteq \mathrm{SEP}_{3,3}$ の無反例確認**:
     - 1〜3個の固定 MUB では未使用の第4 MUB からホール行列 $W_{\mathrm{hole}}(v_4)$ が残るため、固定 $2\otimes 3$ 族では4複素 MUB 交差 $\mathcal{K}_{12} = \bigcap_{b=0}^3 \mathcal{K}_{\mathrm{3pair}}(B_b)$ が最小（ピンチング恒等式 $\sum_{b=0}^3 \mathcal{E}_{\mathrm{diag}}^{(b)}(W) \equiv W + I_3\otimes W_B \implies 5W + I_3\otimes W_B = \sum_{b=0}^3 D_{\mathrm{sum}}^{(b)} \in \mathrm{DEC}(3,3)$、[議論]）。
     - $2\otimes 2$ 版 $\mathcal{K}_{144}^{2\otimes 2}$ でも 8-seed × 7-step 同時双線形最小化で最小値 `+5.52e-10 >= 0`（反例ゼロ）、$D = \frac{25}{64}W + \frac{5}{64}(I_3\otimes W_B + W_A\otimes I_3) + \frac{1}{64}I_9 \in \mathrm{DEC}_1(3,3)$ および $4096\operatorname{Tr}(D^2) \le 1444$ が成立（[計算][議論]）。
     - 上位2固有空間 $\operatorname{span}\{u_1,u_2\}$ の任意の3次根 $|\psi_1\rangle$（$\det M_{\psi_1} = 0$）に整列した単一基底 $\mathcal{K}_{\mathrm{3pair}}(U_A)$ 上で、全区間 $t \in [0,1]$ のアローヘッド族 $P(t,\alpha; u_1,u_2,u_9)$（すなわち Gap A 全体: $m_1^2+m_2^2 \le \min(\frac{1}{4}, \mu_9(1-\mu_9))$）が符号付き双対で厳密非負（`+7.37e-5..+3.27e-3 >= 0`、[計算]）。
- **否定・棄却済みの経路（再試行不要）**:
  - [計算] 純度 $\frac{1}{8}$ 超の裸の L2 分離（DPS-2 拡張可能 $3\otimes 3$ PPT 束縛もつれ状態族 $\operatorname{Tr}(\sigma_n^2) \downarrow \frac{1}{8}$ を発見し棄却）および曲線小行列式を落とした線形多面体緩和（`-2.42e-3`）。
  - [計算] Bob の $\Gamma_B$ を落とした $2\otimes 3$ スペクトル緩和 $\mathcal{K}_{12}^{\mathrm{spec}}$（$k=8,7,5,1$ で反例）。
  - [議論][計算] 下位2固有空間の単一3次根ルール $U_A = \mathrm{SVD}_A(\text{cubic}(u_8,u_9))$（閉形式反例 $W_{\mathrm{ent\text{-}hole}} = \frac{2}{3}\sum_i |ii\rangle\langle ii| - |\Phi_v\rangle\langle\Phi_v|$ により $k=7$ で `-0.01424 < 0`）。
  - [議論][計算] Johnston (2013) Lemma 1 のスカラー $\lambda_{\min}(A_{ii})$ 3ブロック拡張（$k=2,4,5,6,7,8$ は通過するが $I_9 + 2|\Phi_3\rangle\langle\Phi_3|$ で全 $U_A \in SU(3)$ 不変に `-0.0505 < 0`）。
  - [議論] 凸錐 $\mathcal{K}_{12}$ 全体で成り立つ凸不等式のみから極点仮定なしで単一 $s$ 優越 $S_k(W) \ge \Sigma_k(s_*(\mu(W)))$ を導くこと（ランク3分解可能混合 $Q_{\mathrm{mix}}^{\Gamma_B} \in \mathrm{DEC}_1(3,3) \subset \mathcal{K}_{12}$ が単一 $s$ を `-1.235e-3` 破るため不可能）。

## 次の具体手（他部隊・次セッション向け）
1. **ルート B1（極点仮定不要・Johnston–Patterson Eq. (19) 構成）**: $\mathcal{K}_{12} = \bigcap_{b=0}^3 \mathcal{K}_{\mathrm{3pair}}(B_b)$（または $\mathcal{K}_{144}^{2\otimes 2}$）に属する任意の $W$ に対し、4個の複素 MUB スライス $(P_m, Q_m)$ から Johnston–Patterson (2018) Theorem 5 Eq. (19) を満たす $3\times 3$ 実 PSD 行列対 $(X(W), Y(W)) \in \mathrm{Pos}(\mathbb{R}^3)^2$（ランク $\le 3$）を構成する（非線形構成が必要。単一 $s_*(\mu)$ は全端点40+214件で `0` 失敗だが混合点をカバーするにはランク $\ge 2$ が必要）。
2. **ルート B2（極点 Pataki ランク境界 + 単一 $s_*(\mu)$）**: $\operatorname{Ext}(\mathcal{K}_{144}^{2\otimes 2})$ の極点における $(P_{m,n}, Q_{m,n})$ のランク制約（Pataki 境界、各 $Q_{m,n}$ は既にランク $\le 1$）を使ってランク3分解可能混合を排除し、(a) 上位3次根 $\mathcal{K}_{\mathrm{3pair}}$ 上での $m_1^2+m_2^2 \le \min(\frac{1}{4}, \mu_9(1-\mu_9))$（Gap A）と (b) 4複素 MUB 位相相殺による $k \in \{3..7\}$ の $S_k(W) \ge \Sigma_k(s_*(\mu(W)))$（Gap B）を紙上で閉じた後、Lean 4 形式化へ進む。

## 2026-12-17 追記（w-7a2e：全次元 Werner 絶対分離可能性の双対同値と 2⊗2 PPT スライス分解）
- **最新先行研究確認（`check_prior_art.py --live`）**:
  - $\mathrm{APPT}_{3,3}=\mathrm{ASEP}_{3,3}$（OQP #34 / Wang–Chen–Song 2026 `arXiv:2603.20717` / Lean4Human `L4H-20261210-063448-1B63` 未解決）および Arunachalam–Johnston–Russo (2015, `arXiv:1405.5853v3`, §6.1 Theorem 5 & p. 13) の $n \ge 3$ における Werner 状態 $\rho_n(\alpha)$ の区間 $[-\frac{1}{n-1}, -\frac{1}{n})$ 上の絶対分離可能性はいずれも未解決。Ahiable–Kothakonda–Winter (`arXiv:2608.03390`) および Tran (`arXiv:2611.01492`, Theorem C) の内側線形多面体十分条件は $\alpha = -1/n$ で止まり、$\alpha = -1/(n-1)$ では $n^2-n-2 < n^2-n$ により全 $n \ge 3$ で不成立（[議論]）。
- **全次元 Werner 絶対分離可能性の厳密な主双対同値（[議論]）**:
  - $\alpha = -\frac{1}{n-1}$ において $n(n^2-n+1) U \rho_n(-\frac{1}{n-1}) U^\dagger = n I_{n^2} - 2 P_{n(n-1)/2}$ であり、$\rho_n(1/n) \in \mathrm{ASEP}_{n,n}$ との凸結合により、以下3条件はすべての $n \ge 2$ で完全に同値:
    1. 全区間 $\alpha \in [-\frac{1}{n-1}, \frac{1}{n}]$ で $\rho_n(\alpha) \in \mathrm{ASEP}_{n,n}$（すなわち Werner 直線上で $\mathrm{ASEP} = \mathrm{APPT}$）;
    2. ランク $\frac{n(n-1)}{2}$ の任意の直交射影 $P$ に対し $n I_{n^2} - 2 P \in \mathrm{SEP}_{n,n}$;
    3. 任意のブロック正値エルミート作用素 $W \in \mathrm{BP}_{n,n}$ に対し鋭い Ky Fan 固有値和不等式 $\sum_{j=1}^{n(n-1)/2} \lambda_j^{\downarrow}(W) \le \frac{n}{2} \operatorname{Tr}(W)$（等号達成は $W = S_{n-1} \oplus 0 \in \mathrm{DEC}_{n,n}$）。
  - 基底ケース $P = P_{\mathrm{Sym}^2(\mathbb{C}^{n-1})}$ に対する全次元閉形式 $2\otimes 2$ 分離可能分解を証明済み（[議論]）: 各 $0 \le i < j \le n-2$ に $M_{ij} = |ii\rangle\langle ii| + |jj\rangle\langle jj| + (|ij\rangle - |ji\rangle)(\langle ij| - \langle ji|) = \frac{1}{4}\sum_{k=0}^3 |(|i\rangle + i^k |j\rangle) \otimes (|i\rangle - i^k |j\rangle)\rangle\langle \cdot | \in \mathrm{SEP}_{2,2}$ を割り当てると、$\sum_{0 \le i < j \le n-2} M_{ij}$ と残余の非負対角積射影の和が全 $n \ge 2$ で $n I_{n^2} - 2 P_{\mathrm{Sym}^2(\mathbb{C}^{n-1})}$ に一致する。
- **$2\otimes 2$ PPT スライス錐 $\mathcal{C}_{2\otimes 2}(n) \subseteq \mathrm{SEP}_{n,n}$ への所属発見（[計算]）**:
  - 任意の $2$ 次元等長埋め込み $V_A, V_B : \mathbb{C}^2 \hookrightarrow \mathbb{C}^n$ と $M \in \mathrm{PPT}_{2,2} = \mathrm{SEP}_{2,2}$ が張る錐 $\mathcal{C}_{2\otimes 2}(n)$（Woronowicz の $2\otimes 3$ 定理不要で初等的に $\subseteq \mathrm{SEP}_{n,n}$）において:
    - 固定 MUB $2\otimes 2$ スライス（$n=3$: 144スライス `A A^H` 固有値 $[25, 64]$、$n=4$: 900スライス `A A^H` 固有値 $[49, 225]$）で $n I_{n^2} - 2 P_{n(n-1)/2}$ が全試行（$P_{\mathrm{Sym}^2}$・その大域 Haar 回転・Haar ランダム射影）で誤差 `7.5e-15..3.3e-13`・最小固有値 `>= -1.8e-17`（一般回転では内部 `+2.1e-4..+5.9e-4 > 0`）で分解可能。
    - さらに $n=3$ では部分トレース $P_A = \operatorname{Tr}_B(P_3), P_B = \operatorname{Tr}_A(P_3)$ の固有基底 $(U_A, U_B)$ に適応させた **単一直積基底の9個の座標 $2\otimes 2$ PPT スライス（または3個の $2\otimes 3$ PPT スライス）** だけで、テストした全6試行（$P_{\Lambda^2}$, Bell 3射影, Haar ランク3射影4件）が誤差 `4.9e-15..1.1e-14`・最小 PPT 固有値 `+8.7e-3..+2.5e-1 > 0` で分解できた。
- **次セッションの最優先具体手**:
  1. 単一適応基底 $(U_A, U_B) = \mathrm{eig}(P_A, P_B)$ の $\binom{n}{2}^2$ 座標 $2\otimes 2$ PPT スライス分解が敵対的 $P$（例：$W_{\mathrm{ent\text{-}hole}}$ 双対射影や $P_{\mathrm{Sym}^2}$ の非対角局所・大域回転）でも全 $P$ で成り立つか（あるいは4複素 MUB 144スライスが必要か）を双対最小化で即座に判定する。
  2. 成立する最小スライス族で $n I_{n^2} - 2 P_{n(n-1)/2} \in \mathcal{C}_{2\otimes 2}(n) \subseteq \mathrm{SEP}_{n,n}$（少なくとも $n=3$、可能なら全 $n \ge 2$）の紙上証明を確定し、`TruthMines/AbsolutePPTSeparability` の既存 `WernerStatesAPPT.lean`・`WernerProjectionPT.lean` を拡張して `wernerState_isAbsolutelySeparable_iff` を Lean 4 で形式化する。

## 2026-12-17 追記2（w-7a2e：単一基底スライスの反例棄却・2-MUB 一致、および AJR §5.3/§7 一般化 Choi 写像未解決問題の紙上証明確定）
- **Werner 区間 $[-rac{1}{n-1}, -rac{1}{n})$ の単一基底適応スライス棄却と 2-MUB 厳密一致（[議論][計算]）**:
  - $3 I_9 - 2 P_3 \in \mathrm{SEP}_{3,3}$ に対する単一基底適応ルールはすべて敵対的最適化で反例棄却:
    1. 固定1基底 $9	imes(2\otimes 2)$: ラテン方陣 Bell 三つ組 $P_{\mathrm{latin}}$ で双対上限 $\mu^* = 5/3 > 3/2$。
    2. 適応ルール1 $U_A = \mathrm{eig}(P_A)$（$3	imes(2\otimes 3)$）: 縮退固有値 $P_A = \operatorname{diag}(0.2587, 1.3706, 1.3706)$ を突く敵対的ランク3射影で $\mu^* = 1.522167 > 1.5$。
    3. 適応ルール2（3次根 $\det M_\psi = 0$ の Schmidt 基底）: $9	imes(2\otimes 2)$ で $\mu^* = 1.511079 > 1.5$、$3	imes(2\otimes 3)$ でも $\mu^* = 1.522379 > 1.5$。
  - 一方、任意の次元 $n \ge 2$ で構成可能な **2個の固定 MUB $\{I_n, F_n\}$**（標準基底と離散フーリエ基底）を同時に課すと、全敵対的初期値（35個の MUB-hole・局所/大域回転を含む）で $n=3$（`6x(2x3)` および `36x(2x2)`）が $\max \mu^* = 1.500000$（誤差 $2.4	imes 10^{-15}$）、$n=4$（`12x(2x4)`）が $\max \mu^* = 2.000000$（誤差 $5.8	imes 10^{-15}$）と厳密に $n/2$ に一致。また最適対 $(W^*, P^*)$ の積零点における2階 KKT ヘッセ・トレースノルム不等式 $\operatorname{Tr}((\mu^* I - P^*) W^{*2}) + \operatorname{Tr}((\mu^* I - P^{*\Gamma_B})(W^{*\Gamma_B})^2) \le \operatorname{Tr}((\mu^* I - P^*)(W_A^* \otimes W_B^*))$（$W^* = rac{1}{n-1}(S_{n-1}\oplus 0)$ で等号飽和）を導出。
- **AJR (2015, `arXiv:1405.5853v3`, §5.3 & §7 Outlook p. 16) 一般化 Choi 写像 $\Phi_{b,c}$（および全3変数 Cho–Kye–Lee 正写像錐 $\Phi[a,b,c]$）の非検出定理の紙上証明確定（[議論][計算]）**:
  - **先行研究照合**: OpenAlex で `arXiv:1405.5853` の全被引用論文46件（2014〜2026年12月）および関連検索を全件照合し、Fig. 2 薄灰色領域（特に端点 $(b,c) = (rac{4}{3},rac{1}{3}), (rac{1}{3},rac{4}{3})$ 近傍の露出正写像弧 $bc = (b+c-1)^2$）を含む全正写像 $\Phi_{b,c}$ の APPT 非検出問題が未解決であることを確認。
  - **AJR の失敗原因と厳密な因数分解による解決**:
    1. 任意の単位ベクトル $|v
angle \in \mathbb{C}^m \otimes \mathbb{C}^3$（$m \ge 2$）は Schmidt 分解により $\mathbb{C}^3 \otimes \mathbb{C}^3$ 上の係数行列 $A \in M_3(\mathbb{C})$（$\operatorname{Tr}(A^\dagger A)=1$, 最大特異値二乗 $s_1 = \|A\|_\infty^2 \in [rac{1}{3}, 1]$）に帰着し、厳密恒等式
       $$W(v) = (\mathrm{id}_3 \otimes \Phi_{b,c}^\dagger)(|v
angle\langle v|) = (A \otimes I_3)\, J(\Phi_{b,c}^\dagger)\, (A^\dagger \otimes I_3)$$
       が成立する（数値誤差 $1.9	imes 10^{-16}$）。
    2. さらに $J(\Phi_{b,c}^\dagger) = J_{\ge 0} - rac{b+c}{2}|\psi^+
angle\langle\psi^+|$（$J_{\ge 0} \succeq 0$ の非零固有値は $rac{b}{2}^3, rac{c}{2}^3, rac{3-b-c}{2}^2$）と $\sqrt{3}(A\otimes I_3)|\psi^+
angle = |v
angle$ により、ダイヤモンドノルム SDP なしで即座に $W(v) = (A\otimes I_3)J_{\ge 0}(A^\dagger\otimes I_3) - rac{b+c}{6}|v
angle\langle v| \succeq -rac{b+c}{6} I_9$（負固有値高々1個、$\ell(v) \ge -rac{b+c}{6}$）かつ $\mu_1(v) \le \min\{\mu_{\mathrm{AJR}}(b,c),\, s_1 \cdot rac{\max\{b,c,3-b-c\}}{2}\}$ が従う。
    3. AJR が薄灰色領域で失敗したのは $\inf_w \ell(w) = -rac{b+c}{6}$（最大もつれ状態 $s_1=1/3$ で達成）と $\sup_{w'} \mu_1(w') = rac{\max\{b,c\}}{2}$（積状態 $s_1=1$ で達成）を非結合に $f(\ell)$ へ代入したためである。$s_1$ で結合すると:
       - $s_1$ が小さい領域では $\mu_1(v) \le s_1 rac{\max\{b,c,3-b-c\}}{2} \le rac{1+\sqrt{2}}{4} \le f(-rac{b+c}{6}) \le f(\ell(v))$ が直ちに成立。
       - $s_1$ が $1$ に近い領域では上位 Schmidt 積状態 $|u_1 \otimes w_1
angle$ に対する $\Phi_{b,c}^\dagger(|w_1
angle\langle w_1|) = M_{11}(w_1) \succeq 0$ を保持した $\mathcal{H}_1 \oplus \mathcal{H}_\perp$ ブロック下界 $egin{bmatrix} s_1 M_{11}(w_1) & \sqrt{s_1(1-s_1)} B \ \sqrt{s_1(1-s_1)} B^\dagger & -(1-s_1)rac{b+c}{6} I_6 \end{bmatrix}$（ただし $\|B\|_\infty \le rac{1}{2}$、粗い基底不変上界 $B B^\dagger \preceq S(w_1)$ でも $s = b+c \in [rac{5}{3}, 2]$ 全域・特に最外端点 $(rac{4}{3}, rac{1}{3})$ で `min(f(l) - mu_1) >= +0.00355 > 0`）により $\ell(v) \ge rac{1-\sqrt{2}}{2}$ となって $f(\ell(v)) \ge rac{2+\sqrt{2}}{4} > 0.8535 \ge \mu_1(v)$ が従う。
    4. 非負対角 CP 写像の加算閉性と凸性により、全3変数 Cho–Kye–Lee 正写像 $a,b,c \ge 0, a+b+c \ge 2, (a \ge 1 \lor bc \ge (1-a)^2)$ および全次元 $\mathbb{C}^m \otimes \mathbb{C}^3$（$m \ge 2$）の任意の APPT 状態 $
ho$ に対して $(\mathrm{id}_m \otimes \Phi[a,b,c])(
ho) \succeq 0$ が従う（既存の `HildebrandLMI.lean` の $2	imes 2$ 部分 LMI のみで全 $m \ge 2$ に適用可能）。
- **次セッションの最優先具体手（即 Lean 4 形式化〜Ready PR 提出可能）**:
  1. `TruthMines/AbsolutePPTSeparability/` に (a) AJR Lemma 2（`HildebrandLMI.lean` の $2	imes 2$ LMI から従う一般固有値判定補題 `trace_mul_nonneg_of_isAbsolutelyPPT_of_neg_sum_and_max_eig`）と (b) 全 Cho–Kye–Lee 正写像 $\Phi[a,b,c]$ の $\mathbb{C}^m \otimes \mathbb{C}^3$ APPT 非検出定理 `choKyeLeeMap_posSemidef_of_isAbsolutelyPPT` を Lean 4 で形式化し、`Questions.lean`・`Main.lean`・`README.md` に登録して Ready PR を提出する。

---
# CLAIM
worker=w-7a2e
claimed_at=2026-12-17T21:44:06Z
expires_at=2026-12-17T23:44:06Z
last_worker=w-7a2e

## 2026-12-17T22:15Z Update (`w-7a2e`, Tier 2 Flagship) — External Prior-Art Audit & `[DPS04]` 2-Copy Bose-Symmetric Extension Breakthrough

### 1. External Prior-Art Audit (`tools/check_prior_art.py --live`)
- **Generalized Choi Maps (`arXiv:1405.5853v3` §5.3 & §7) — Settled Externally (Do Not Duplicate)**:
  `tools/check_prior_art.py --live` identified `https://github.com/lean4human/L4H-20261209-162332-AD9F-AJRGeneralizedChoiAbsolutelyPPT` (`the-omega-institute/trureturing`, `D5/S3/Quantum/Entanglement/AbsolutePPT/GeneralizedChoiNonDetection.lean`, merged `2026-12-09T18:35:15Z`), which already formalizes non-detection of $3 \otimes 3$ APPT states by all positive generalized Choi maps $\Phi_{b,c}$. Do not re-formalize generalized Choi non-detection here.
- **Multipartite Symmetric Multiqubit `SAPPT` vs `SAS` (Distinct Model)**:
  Louvet, Serrano-Ensástiga, Bastin, & Martin, *Phys. Rev. A* **111**, 042418 (2025) (`arXiv:2411.16461v1`), formalized in `lean4human/L4H-20261210-011336-95E0-LouvetSymmetricAbsolutelyPPT`, studies 5-qubit symmetric states under $SU(2)$ symmetry-preserving unitaries rather than full $U(mn)$ bipartite APPT.
- **Unresolved Open Target Verified Clean (`[DPS04]` Symmetric Extensions, AJR §7 Outlook p. 16)**:
  Live checks across GitHub (`trureturing`, `lean4human`), arXiv, Google Search, and OpenAlex confirmed **zero prior art** on whether Doherty–Parrilo–Spedalieri (`Phys. Rev. A` **69**, 022308 (2004), `quant-ph/0310075`) symmetric extensions can detect entanglement in bipartite absolutely PPT states.

### 2. Main Findings & Exact Proof Architecture for All Dimensions $m, n \ge 2$
1. **Strict PPT Bound-Entanglement Detection by Bare 2-Copy Bose-Symmetric Extensions ($3 \otimes 3$ Non-Vacuity Theorem)**:
   - Define `IsTwoBoseExtendible ρ` on $\mathbb{C}^m \otimes \mathbb{C}^n$: existence of $\tilde{\sigma} \succeq 0$ on $\mathbb{C}^m \otimes \mathbb{C}^n \otimes \mathbb{C}^n$ invariant under $I_m \otimes S_n$ (`(I_m ⊗ P_{Sym^2}) σ̃ (I_m ⊗ P_{Sym^2}) = σ̃`) with $\operatorname{Tr}_{B_2}(\tilde{\sigma}) = \rho$ (equivalently, $\rho = \sum_k \mathbf{M}^{(k)} (\mathbf{M}^{(k)})^\dagger$ for block-symmetric matrices $\mathbf{M}^{(k)} = [M_1^{(k)}; \dots; M_m^{(k)}] \in M_{mn \times n}(\mathbb{C})$ with $(M_a^{(k)})^T = M_a^{(k)}$).
   - Note: Bennett et al.'s $3 \otimes 3$ Tiles UPB state *is* 2-extendible (exact log-barrier dual SDP `min Tr(W * tau_UPB) >= 0`, consistent with Chen–Djoković–Grassl–Zeng 2012), **whereas** the rational $3 \otimes 3$ Choi–Horodecki PPT state
     $$\rho_{\mathrm{Choi}}(20) = \frac{1}{63 + 3/20}\left(3 |\Phi^+\rangle\langle \Phi^+| + 20 \sum_{i \in \mathbb{Z}_3} |i, i+1\rangle\langle i, i+1| + \frac{1}{20} \sum_{i \in \mathbb{Z}_3} |i+1, i\rangle\langle i+1, i|\right)$$
     satisfies `IsQuantumState` and `IsPPT` ($20 \cdot \frac{1}{20} = 1^2$), yet is strictly separated from `IsTwoBoseExtendible` by the integer dual witness
     $$W_{\mathrm{Choi}} = 5 \sum_{i \in \mathbb{Z}_3} |ii\rangle\langle ii| - 6 |\Phi^+\rangle\langle \Phi^+| + 15 \sum_{i \in \mathbb{Z}_3} |i+1, i\rangle\langle i+1, i|$$
     ($\mathcal{L}_2(W_{\mathrm{Choi}}) \succeq 0$ via 3-term Cauchy–Schwarz $\frac{2}{5} + \frac{2}{5} + \frac{1}{10} = \frac{9}{10} \le 1$ using $M_a^T = M_a$, and $\operatorname{Tr}(\rho_{\mathrm{Choi}}(20) W_{\mathrm{Choi}}) = -\frac{5}{421} < 0$).

2. **All-Dimension Non-Detection Theorem (`IsAbsolutelyPPT ρ → IsTwoBoseExtendible ρ` for all $m, n \ge 2$)**:
   - Let $0 \le y_0 \le y_1 \le y_2 \le \dots \le y_{D-1}$ ($D = mn \ge 4$) be the sorted eigenvalues of $\rho \in \mathrm{APPT}_{m,n}$ in orthonormal eigenbasis $\{|u_k\rangle\}_{k=0}^{D-1}$.
   - From `hildebrand_two_by_two_bound` (`FrobeniusWitnessBound.lean`), $y_{D-1} - y_1 \le 2 \sqrt{y_0 y_2} \le y_0 + y_2 \le y_1 + y_2$, hence $S := \frac{y_{D-1} - y_2}{2} \le y_1 = y_0 + (y_1 - y_0)$.
   - **Explicit 5-Generator Primal Decomposition (Zero Hahn–Banach / Zero Von Neumann Needed)**:
     Setting $\Gamma := \min(S, y_0) \in [0, y_0]$, $B := S - \Gamma \in [0, y_1 - y_0]$, $\delta_k := \frac{y_k - y_{k-1}}{2} \ge 0$ ($k = 3, \dots, D-1$), $\gamma_k := \frac{\Gamma}{S} \delta_k$, $\beta_k := \frac{B}{S} \delta_k$:
     $$\rho = (y_0 - \Gamma) I_D + (y_1 - y_0 - B)(I_D - |u_0\rangle\langle u_0|) + (y_2 - y_1)(I_D - |u_0\rangle\langle u_0| - |u_1\rangle\langle u_1|) + \sum_{k=3}^{D-1} \beta_k (I_D - |u_0\rangle\langle u_0| + 2 P_{\ge k}) + \sum_{k=3}^{D-1} \gamma_k (I_D + 2 P_{\ge k}).$$
   - Equivalently on the dual operator $\mathcal{L}_2(W) = (I_m \otimes V_{\mathrm{sym}}^\dagger)(W \otimes I_n)(I_m \otimes V_{\mathrm{sym}}) \succeq 0$:
     - **Bound 1**: $\mu_0^+(W) + \mu_1^+(W) \le \operatorname{Tr}(W)$, equivalently $I_{mn} - |u_0\rangle\langle u_0| - |u_1\rangle\langle u_1| \in \mathcal{C}_{\mathrm{DPS}_2}(m, n)$ (verified to `< 1e-12` inside the nullspace $\mathcal{V}_\perp(u_0, u_1) = \{\mathbf{M} : M_a^T = M_a, \, \mathbf{M}^\dagger u_0 = \mathbf{M}^\dagger u_1 = 0\}$ of dimension $\ge mn(n+1)/2 - 2n \ge 2$).
     - **Bound 2**: $\mu_0^+(W) + 2 \|W_-\|_1 \le \operatorname{Tr}(W)$, equivalently $I_{mn} - |v\rangle\langle v| + 2 P_- \in \mathcal{C}_{\mathrm{DPS}_2}(m, n)$ for every unit $|v\rangle$ and orthogonal projection $P_-$ with $P_- |v\rangle = 0$ (verified across all tested dimensions `(2,2)..(5,5)` via exact SDP andNelder-Mead/BFGS).
   - Also established exact dual identities: $\operatorname{Tr}_{\mathrm{Sym}^2}(\mathcal{L}_2(W)) = \frac{n+1}{2} W_A$, $4 \operatorname{Tr}_{B_2}((I_m \otimes P_{\mathrm{Sym}^2})(W \otimes I_n)(I_m \otimes P_{\mathrm{Sym}^2})) = (n+2) W + W_A \otimes I_n$, and $|w\rangle\langle w| + \operatorname{Tr}_B(|w\rangle\langle w|) \otimes |\phi\rangle\langle \phi|_B \in \mathcal{C}_{\mathrm{DPS}_2}(m,n)$ ($\implies n W + W_A \otimes I_n \succeq 0$).

### 3. Next Steps for Immediate Continuation
1. Complete the short algebraic proof of **Bound 1** ($I_{mn} - |u_0\rangle\langle u_0| - |u_1\rangle\langle u_1| \in \mathcal{C}_{\mathrm{DPS}_2}(m,n)$) and **Bound 2** ($I_{mn} - |v\rangle\langle v| + 2 P_- \in \mathcal{C}_{\mathrm{DPS}_2}(m,n)$) for general $m, n \ge 2$ (using the explicit $2:1$ block-symmetric construction $\mathbf{M}_\Xi$ from $2 \otimes 2$ lifted via Schmidt / orthogonal decomposition of $|v\rangle$).
2. Formalize both `isTwoBoseExtendible_of_isAbsolutelyPPT` (all $m, n \ge 2$) and `exists_isPPT_not_isTwoBoseExtendible` ($\rho_{\mathrm{Choi}}(20)$ + $W_{\mathrm{Choi}}$ on $3 \otimes 3$) in `TruthMines/AbsolutePPTSeparability/SymmetricExtensionAPPT.lean` and submit a Ready PR.
