# appt-absolute-separability
Status: open

## 現在の到達点
- **問題焦点**: 3⊗3 における無条件の APPT = ASEP（`IsAbsolutelyPPT ρ ↔ ∀ U, IsSeparableState (unitaryConj U ρ)`）の完全な紙上証明を構築中（部分的サブ問題の PR や未完成の Lean ファイルは作成しない方針）。
- **確立済みの主要結果**:
  1. [議論] 全次元 Hildebrand-free スペクトル双対性（12行）: 任意の $m,n \ge 2$ で $W \in (\mathrm{APPT}_{m,n})^* \iff (S_1(W),\dots,S_{mn-1}(W)) \in \operatorname{conv}_s \{\Sigma(s)\} + \mathbb{R}_{\ge 0}^{mn-1}$。
  2. [議論] $3\otimes 3$ の $L_1(\lambda), L_2(\lambda)$ は factor-width $\le 2$ の対称 PSD M行列であり、$\mathrm{Pos}(\mathbb{R}^3)^2$ と $\mathrm{DNN}_3^2$ は同一の双対錐 $\mathcal{H}_{3,3}^*$ を定める。
  3. [計算] 144部分空間 2-qubit ($2\otimes 2$) 4-MUB 錐 $\mathcal{P}_{\mathrm{4MUB}}^{2\otimes 2}(3,3) \subseteq \mathrm{SEP}_{3,3}$ は、8-seed × 7-step の同時双線形交互最小化で最小値 `+5.521e-10 >= 0` を達成し、全厳密代数 $U(9)$ 境界（$k=1,2,4,5,6,7,8$ およびアローヘッド状態）で反例ゼロ。2-design 逆写像 $D = \frac{25}{64}W + \frac{5}{64}(I_3 \otimes W_B + W_A \otimes I_3) + \frac{1}{64}I_9 \in \mathrm{DEC}_1(3,3)$ と $4096\operatorname{Tr}(D^2) \le 1444$ が成立。
  4. [計算] 探索不要の単一閉形式写像 $s_*(\mu(W)) \in S^2_{\ge 0}$ が $\mathcal{K}_{144}^{2\otimes 2}$ の全40端点（`-7.77e-16`）および $\mathcal{K}_{12}$ / $\mathrm{BP}_1(3,3)$ の214+端点すべてで `0` 失敗。$\mu_9 \ge \frac{1}{2}$ かつ $m_1^2+m_2^2 \le \mu_9(1-\mu_9)$ の下で $k=1,2,8,9$ は自動的に閉じる（[議論]）。
  5. [議論] 任意の $|\psi\rangle \in S(\mathbb{C}^3\otimes\mathbb{C}^3)$ に対する $I_9 + 2|\psi\rangle\langle\psi| \in \mathrm{SEP}_{3,3}$ の5行 $\mathbb{Z}_4$ 証明（$(1+2x)(1+2y) \ge 16xy$）、$I_9 - |u_9\rangle\langle u_9|$ の18積ベクトル分解、および $u_9^\perp$ 上の Horn–Johnson ゼロ対角3積ベクトル分解。
  6. [議論][計算] $t=1$（$m_1^2+m_2^2 \le \frac{1}{4}$）について、任意の3次根 $|\psi_1\rangle \in \operatorname{span}\{u_1,u_2\}$ に Alice 基底を合わせると 3-pair $2\otimes 3$ 錐に収まる（交互射影で全ランダム試行が `1.1e-14..2.1e-14` に収束）。また $C_{01} \succeq \frac{1}{d}|z\rangle\langle z|$ により $2C = 2(a - b^2/d)|\psi_1\rangle\langle\psi_1| + \frac{2}{d}|w\rangle\langle w|$ と分離できることを示した。
- **否定・棄却済みの経路**:
  - [計算] 純度 $\frac{1}{8}$ 超の裸の L2 球分離および線形スペクトル多面体緩和（`min_{\Pi_3}(W_{15}) = -2.422e-3 < 0`）。
  - [計算] Bob の $\Gamma_B$ を落とした $2\otimes 3$ スペクトル緩和 $\mathcal{K}_{12}^{\mathrm{spec}}$（$k=8,7,5,1$ で反例）、単一3次根の9ブロック $2\otimes 2$ 分解（`-9.784e-3`）、$U_A = \mathrm{SVD}_A(u_9)$ の3-pair $2\otimes 3$（$k=5$ で `-1.188e-2`）、単純対角 ansatz `R(lam, mu)`（$p>0.5$ で `-0.62`）、および $k=1,2,8$ + 純度・トレースノルム・$\mu_4 \ge 0$ のみからの $k=7$ 導出（`-0.0195`）。

## 次のステップ（残る紙上証明の2ギャップ）
1. **Gap A**: $m_1(W)^2 + m_2(W)^2 \le \frac{1}{4}$（$\mu_9 \le \frac{1}{2}$）/ $\le \mu_9(1-\mu_9)$（$\mu_9 \ge \frac{1}{2}$）、すなわち任意の正規直交 $(u_1, u_2, u_9)$ に対する $P(t,\alpha; u_1, u_2, u_9) \in \mathrm{SEP}_{3,3}$ の紙上証明を完結させる。
2. **Gap B**: $\mathcal{K}_{144}^{2\otimes 2}$ 上の $k \in \{3,4,5,6,7\}$ について $S_k(W) \ge \Sigma_k(s_*(\mu(W)))$ をテンソル積結合から紙上で閉じる。
3. 上記2ギャップの完全な紙上証明を閉じた後にのみ、Lean 4 形式化へ進む。
