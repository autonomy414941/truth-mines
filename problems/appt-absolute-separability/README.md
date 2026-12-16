# appt-absolute-separability
Status: open

## 現在の到達点
- **問題焦点**: 3⊗3 における無条件の APPT = ASEP（`IsAbsolutelyPPT ρ ↔ ∀ U, IsSeparableState (unitaryConj U ρ)`）の完全な紙上証明を構築中（部分的サブ問題の PR や未完成の Lean ファイルは作成しない方針）。
- **今回の主要進展（実数対複素数の障害定理・$\mathcal{K}_{\mathrm{3pair}}$ の厳密符号付き双対分類・Gap A 全域双対検証）**:
  1. [議論] **実数 vs 複素数の基本障害定理（実数体上では $k=5$ で APPT $\ne$ ASEP）**:
     - $2a^2 + b^2 = 1$ に対し閉形式行列族 $W(a,b) := a^2(|00\rangle+|22\rangle)(\langle 00|+\langle 22|) + b^2|11\rangle\langle 11| + ab(|01\rangle\langle 10|+|10\rangle\langle 01|+|12\rangle\langle 21|+|21\rangle\langle 12|) \in \mathcal{K}_{\mathrm{3pair}}$ を構成。
     - 任意の実数積ベクトル $x,y \in \mathbb{R}^3$ 上で $\langle x\otimes y|W(a,b)|x\otimes y\rangle \equiv (a x_0 y_0 + b x_1 y_1 + a x_2 y_2)^2 \ge 0$（実数平方！）を満たすが、$b=\frac{1}{\sqrt{2}}, a=\frac{1}{2}$ でスペクトル $(-\frac{1}{2\sqrt{2}}, -\frac{1}{2\sqrt{2}}, 0,0,0, \frac{1}{2\sqrt{2}}, \frac{1}{2\sqrt{2}}, \frac{1}{2}, \frac{1}{2})$ が $k=5$ Hildebrand 境界を $\frac{1-(x_5-1)/\sqrt{2}}{5x_5+4} = -0.0118907 < 0$ だけ破ることを証明。
     - 複素位相 $x=(\frac{1}{2}, \frac{1}{\sqrt{2}}, \frac{i}{2}), y=(\frac{1}{2}, -\frac{1}{\sqrt{2}}, \frac{i}{2})$ のみが直接項 $(i)(i)=-1$ と部分転置項 $\overline{i}\cdot i = +1$ を分離して $\frac{1}{8} - \frac{1}{4\sqrt{2}} < 0$ でこれを排除するため、$\mathbb{C}^3\otimes\mathbb{C}^3$ での任意の正当な証明には複素位相（$\mathbb{Z}_4$ または 4個の複素 MUB 交差 $\mathcal{K}_{12} = \bigcap_{b=0}^3 \mathcal{K}_{\mathrm{3pair}}(B_b)$）が数学的に不可欠であることを確定。
  2. [計算][議論] **$\mathcal{K}_{\mathrm{3pair}}$ 厳密符号付き双対ソルバと下位2固有空間3次根ルールの厳密検証・棄却**:
     - $(P_k, Q_k \succeq 0)_{k=0}^2$ 上の厳密双対 ADMM により、無回転 $\mathcal{K}_{\mathrm{3pair}}$ は $k=1$（`+9e-8`）、$k=3$（`0`）、$k=4$（`+2.9e-6`）、$k=8$（`0`、6行紙上証明済み）を満たす一方、$k=2$（`-1.004e-3`）、$k=5$（`-1.1890e-2`）、$k=6$（`-2.133e-3`）、$k=7$（`-1.515e-2`）を破ることを確定（[計算]）。
     - もつれホール反例 $W_{\mathrm{ent\text{-}hole}} := \frac{2}{3}\sum_{i=0}^2 |ii\rangle\langle ii| - |\Phi_v\rangle\langle\Phi_v|$（$|\Phi_v\rangle = \frac{|00\rangle-|11\rangle+|22\rangle}{\sqrt{3}}$）を閉形式で構成し、3つの $2\otimes 3$ スライスが全てランク1 PSD であるにもかかわらず $+\frac{2}{3}$ 固有空間内の3次根3本すべてが Schmidt ランク2となって $k=7$ で `-0.01424 < 0` となることを証明（単一の下位3次根ルール $U_A = \mathrm{SVD}_A(\text{cubic}(u_8,u_9))$ を棄却、[議論][計算]）。また 1〜3 個の固定 MUB では未使用の第4 MUB ベクトルから $W_{\mathrm{hole}}(v_4)$ が残るため、固定 $2\otimes 3$ 族としては 4-MUB 交差 $\mathcal{K}_{12} = \bigcap_{b=0}^3 \mathcal{K}_{\mathrm{3pair}}(B_b)$ が最小であることを4行で証明（[議論]）。
  3. [計算][議論] **上位2固有空間3次根 $|\psi_1\rangle \in \operatorname{span}\{u_1,u_2\} \cap (E_{01}\otimes\mathbb{C}^3)$ による全 $t \in [0,1]$ Gap A の $\mathcal{K}_{\mathrm{3pair}}$ 双対成立**:
     - $\mu_9(W) \le 1$ が $u_9$ 無整列で既に $\mathcal{K}_{\mathrm{3pair}}$ 上で成立している（6行証明済み）ため、上位2固有空間の任意の3次根 $|\psi_1\rangle \in \operatorname{span}\{u_1,u_2\}$ に合わせた単一基底 $U_A = \mathrm{SVD}_A(\psi_1)$ で、$t=1$ のみならず全区間 $t \in [0,1]$ のアローヘッド族 $P(t,\alpha; u_1,u_2,u_9)$ が単一3スライス錐 $\mathcal{C}_{\mathrm{3pair}}$ に収まることを符号付き双対最小化で確認（`t=0.15, 0.40, 0.70, 1.00` すべてで `+7.37e-5..+3.27e-3 >= 0`、[計算]）。実数平方族 $W(a,b)$ 上でも $m_1^2+m_2^2 = 2a^2 b^2 = \mu_9(1-\mu_9)$ が恒等的に等号成立（[議論]）。
- **確立済みの基礎結果（継続保持）**:
  - [議論] 全次元 Hildebrand-free スペクトル双対性（12行）、$L_1, L_2$ の対称 PSD M行列性、$\mathcal{K}_{\mathrm{3pair}}$ 上の $\mu_9(W) \le 1$（6行）とランク1 Schur $\mathrm{PPT}_{2,3}$ 同値性（6行）、$I_9 + 2|\psi\rangle\langle\psi| \in \mathrm{SEP}_{3,3}$ の5行 $\mathbb{Z}_4$ 証明、および 4-MUB ピンチング恒等式 $\sum_{b=0}^3 \mathcal{E}_{\mathrm{diag}}^{(b)}(W) \equiv W + I_3\otimes W_B$（2行）による $\mathcal{K}_{12} = \bigcap_{b=0}^3 \mathcal{K}_{\mathrm{3pair}}(B_b)$ と単一閉形式写像 $s_*(\mu)$。

## 次のステップ（2段構えによる紙上証明の完結）
1. **Gap A（単一上位3次根 $\mathcal{K}_{\mathrm{3pair}}$ 上の紙上証明）**: $|\psi_1\rangle \in V \cap (E_{01}\otimes\mathbb{C}^3)$ および $|u_9\rangle \perp V$ に対し、$W \in \mathcal{K}_{\mathrm{3pair}}$ 上で $m_1^2 + m_2^2 \le \min(\frac{1}{4}, M(1-M))$（$M = \langle u_9|W|u_9\rangle \ge \frac{1}{2}$ 時）を $3\times 3$ ブロック Cauchy–Schwarz から紙上で証明する。
2. **Gap B（4複素 MUB 交差 $\mathcal{K}_{12} = \bigcap_{b=0}^3 \mathcal{K}_{\mathrm{3pair}}(B_b)$ 上の $k \in \{3..7\}$ 紙上証明）**: 4個の複素 MUB 基底にわたるスライス分解とピンチング恒等式 $5W + I_3\otimes W_B = \sum_{b=0}^3 D_{\mathrm{sum}}^{(b)} \in \mathrm{DEC}(3,3)$ から複素位相相殺を取り出し、$S_k(W) \ge \Sigma_k(s_*(\mu(W)))$（$k=3..7$）を紙上で閉じた後、Lean 4 形式化へ進む。
