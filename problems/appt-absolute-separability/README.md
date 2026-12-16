# appt-absolute-separability
Status: open

## 現在の到達点
- **問題焦点**: 3⊗3 における無条件の APPT = ASEP（`IsAbsolutelyPPT ρ ↔ ∀ U, IsSeparableState (unitaryConj U ρ)`）の完全な紙上証明を構築中（部分的サブ問題の PR や未完成の Lean ファイルは作成しない方針）。
- **今回の主要ブレークスルー（3スライス3次根還元定理の発見）**:
  1. [議論] **3ペア $2\otimes 3$ 双対錐 $\mathcal{K}_{\mathrm{3pair}}$ 上の $\mu_9(W) \le 1$（$k=8$）の6行証明**: $W = [A_{ij}]_{i,j=0}^2$ の3つの $2\otimes 3$ 主小行列 $W_{01}, W_{02}, W_{12} \in \mathrm{DEC}(\mathbb{C}^2\otimes\mathbb{C}^3)$ に対し、$P^{(ij)}, Q^{(ij)} \succeq 0$ 上の Cauchy–Schwarz から $\|A_{ij}\|_{\mathrm{op}} \le \sqrt{p_i p_j} + \sqrt{q_i q_j} \le \sqrt{t_i t_j}$（$t_i = \operatorname{Tr} A_{ii}$）を示し、任意の単位ベクトル $|\psi\rangle$ で $\langle\psi|W|\psi\rangle \le (\sum \sqrt{t_i}\|\psi_i\|)^2 \le 1$ を基底回転なしで証明（Woronowicz 不要）。
  2. [議論] **ランク1非対角 $\mathrm{PPT}_{2,3}$ の6行 Schur 補行列同値性と最小ランク2上界**: $\begin{pmatrix} A & |z\rangle\langle\eta| \\ |\eta\rangle\langle z| & B \end{pmatrix} \in \mathrm{PPT}_{2,3} \iff A \succeq \langle\eta|B^{-1}|\eta\rangle|z\rangle\langle z|$ かつ $A \succeq \langle z|B^{-1}|z\rangle|\eta\rangle\langle\eta|$ を証明。2つのランク1 PSD 行列 $|f\rangle\langle f|, |g\rangle\langle g|$ のトレース最小ランク2上界が2次方程式 $a g_1 s^2 - (a^2 + \|g\|^2)s + a g_1 = 0$ で閉形式に解けることを示し、$t=1$ のランダム試験 994/1000 を無パラメータで通過（[計算]）。
  3. [計算][議論] **全 $\mathrm{APPT}_{3,3}$ に対する単一の状態適応3スライス還元 $U_A(\rho) = \mathrm{SVD}_A(\psi_{\mathrm{bot}})$**:
     - 厳密 3-set Dykstra 法による全域 $U(9)$ 敵対的探索の結果、**基底回転なし（$U_A = I_3$）の $\mathcal{K}_{\mathrm{3pair}}$** でも既に $k=1,2,3,4,5,6,8$（真の境界 $x_5 \approx 2.709275$: $x^3-x^2-5x+1=0$ の根、真の $k=6$: $[3^{\times 6}, 1^{\times 3}]/21$）が全て誤差 `1.7e-15..2.3e-15`（境界上で $O(1/\sqrt{k})$ 減衰）で成立し、唯一の反例は $k=7$ 領域のホール集中 $W_{\mathrm{hole}} = \frac{2}{3}(I_3 - \frac{3}{2}|v\rangle\langle v|)\otimes |b\rangle\langle b|$（$\mu = [-\frac{1}{3}, 0^{\times 6}, \frac{2}{3}, \frac{2}{3}]$）のみであることを特定。
     - $\rho$ の下位2固有ベクトル $\operatorname{span}\{u_8(\rho), u_9(\rho)\}$ 内の任意の行列式3次根 $|\psi_{\mathrm{bot}}\rangle$（$\det M_{\psi_{\mathrm{bot}}} = 0$, Schmidt ランク $\le 2$）を取り $U_A(\rho) = \mathrm{SVD}_A(\psi_{\mathrm{bot}})$ と置くと、$W_{\mathrm{hole}}$ 上で $|v\rangle \in |a_0\rangle^\perp = E_{12}$ が単一 $2\otimes 3$ スライスに押し込められて代数的に消滅する（[議論]）。
     - `k=1..8`、$k=1+k=7$ 同時曲線族 $\lambda(d)=[d+2\sqrt{d}, 1^{\times 6}, d, d]$（`3.96e-16..5.01e-16`）、$\lambda_8 > \lambda_9$ 補間族 $\lambda_{78}(d)$（`3.4e-16..5.9e-16`）、および $\mathcal{H}_{3,3}$ のランダム抽出24端点すべてで $(U_A(\rho)^\dagger \otimes I_3)\rho(U_A(\rho)\otimes I_3) \in \mathrm{PPT}_{2,3}^{(0,1)} + \mathrm{PPT}_{2,3}^{(0,2)} + \mathrm{PPT}_{2,3}^{(1,2)} \subseteq \mathrm{SEP}_{3,3}$ が反例ゼロで成立（[計算]）。これにより 144 スライス・4-MUB Clifford 構造を使わずに **3つの $2\otimes 3$ ブロックのみ** へ問題を還元できる見通しが立った。
- **確立済みの基礎結果（継続保持）**:
  - [議論] 全次元 Hildebrand-free スペクトル双対性（12行）、$L_1, L_2$ の factor-width $\le 2$ 対称 PSD M行列性、$I_9 + 2|\psi\rangle\langle\psi| \in \mathrm{SEP}_{3,3}$ の5行 $\mathbb{Z}_4$ 証明、および探索不要の閉形式写像 $s_*(\mu)$。
- **否定・棄却済みの経路**:
  - [計算] 純度 $\frac{1}{8}$ 超の裸の L2 球分離・線形多面体緩和、Bob の $\Gamma_B$ を落としたスペクトル緩和 $\mathcal{K}_{12}^{\mathrm{spec}}$、上位ベクトル $U_A = \mathrm{SVD}_A(u_1)$ のみによる $k=7$ 還元（`1.50e-2` で失敗）、および $\lambda_8=\lambda_9=0$ の非 APPT ランク6射影との混同。

## 次のステップ（3ブロック行列 $\mathcal{K}_{\mathrm{3pair}}$ による紙上証明の完結）
1. **無回転 $\mathcal{K}_{\mathrm{3pair}}$ スペクトル境界の紙上証明**: $3\times 3$ ブロック行列 $W = [A_{ij}]_{i,j=0}^2 \in \mathcal{K}_{\mathrm{3pair}}$（$W_{01}, W_{02}, W_{12} \in \mathrm{DEC}_{2,3}$）に対し、今回証明した $\mu_9(W) \le 1$（6行）と同様のブロック Cauchy–Schwarz / $2\otimes 3$ 分解評価により、$k=1..6$（$m_1^2+m_2^2 \le \min(\frac{1}{4}, \mu_9(1-\mu_9))$ および中間部分和）を紙上で証明する。
2. **下位2固有空間の3次根条件付き $k=7$ 境界の紙上証明**: $\operatorname{span}\{u_8, u_9\}$ が $E_{01}\otimes\mathbb{C}^3$ 内の単位ベクトル $|\psi_{\mathrm{bot}}\rangle = s_0|0,b_0\rangle + s_1|1,b_1\rangle$ を含むときの $\langle u_8|W|u_8\rangle + \langle u_9|W|u_9\rangle$ 上界を $\mathcal{K}_{\mathrm{3pair}}$ 上で証明し、全 $\mathcal{H}_{3,3}$ に対する紙上証明を100%ギャップなしで閉じる。
3. 紙上証明が完全に閉じた後にのみ Lean 4 形式化へ進む。
