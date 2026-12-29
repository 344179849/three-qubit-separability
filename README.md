# Full separability of qubit hyperplane projectors and the sharp three-qubit purity threshold

[中文说明](#中文说明) · [Lean declarations](#statement-map) · [Verification](#verification)

For a three-qubit density matrix $\rho$, the condition $\operatorname{Tr}(\rho^2)\le 1/7$ guarantees full separability after **every** global unitary. This threshold is sharp. In particular, for every unit vector $\psi$, the normalized projector $(I_8-|\psi\rangle\langle\psi|)/7$ is fully separable.

The key inequality holds for every Hermitian three-qubit operator $W$ whose expectation is nonnegative on all complex product vectors.

$$
\lVert W\rVert_F \le \operatorname{Tr} W.
$$

The proof uses two translated chords of the Bloch ball, one for each singular direction. The corresponding ball about $I_8/8$ has Frobenius radius $1/\sqrt{56}$.

**What changes at four qubits?** The sharp purity threshold drops to $11/168$, below the hyperplane purity $1/15$. The explicit rank-15 example is separable across each of the seven bipartitions but fails full separability. Thus among registers with at least two qubits, every normalized hyperplane projector is fully separable precisely for two and three qubits.

## Research materials

| Language | Article | Supplement |
| --- | --- | --- |
| English | [PDF](Hyperplanes-EN.pdf) · [TeX](Hyperplanes-EN.tex) | [PDF](Supplement-EN.pdf) · [TeX](Supplement-EN.tex) |
| 中文 | [正文](Hyperplanes-ZH.pdf) · [源码](Hyperplanes-ZH.tex) | [补充材料](Supplement-ZH.pdf) · [源码](Supplement-ZH.tex) |

The English text is the reference version. The Chinese text is a translation. The manuscripts have no author block in this version. To rebuild the PDFs, compile each TeX file separately with XeLaTeX or Tectonic. Rerun as needed for references. The articles use REVTeX 4.2. The Chinese files also require xeCJK and compatible fonts such as Fandol.

Research draft. No external peer review is claimed. OpenAI ChatGPT and Codex assisted with mathematical derivations, literature searches, Lean proofs, verification scripts, writing and translation.

## Verification

For a quick check, run these commands from the repository root with Python 3.10 or newer. Only the standard library is needed. Leave assertions enabled.

```sh
cd Lean
python check.py
python supplement_checks.py
```

The first script also runs [check_cuts.py](Lean/check_cuts.py) for all seven bipartitions. The second checks the 256 witness entries, 235 constructive examples and identities in S1–S3. [Witness200.csv](Lean/Witness200.csv) represents 200 times the real symmetric witness, ordered from 0000 to 1111. Finite checks do not prove the universal claims.

For the formal proofs, run the following in the same `Lean` directory with Git and elan installed. Lean and mathlib are pinned to v4.19.0. The first run needs network access. The cache download is optional.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

[Verify.lean](Lean/Verify.lean) prints selected definitions and the types and axiom dependencies of 28 declarations. Compare with [Verify.check](Checks/Verify.check), [check.log](Checks/check.log) and [supplement_checks.log](Checks/supplement_checks.log). For file integrity, run `sha256sum -c SHA256SUMS` from the repository root on systems with GNU coreutils.

## Statement map

| Claim | Key declarations |
|---|---|
| Sharp three-site inequality and absolute inclusion | Q.frobenius3, Q.ball3, Q.song_chen, Q.song_chen_orbit |
| Strict hull inclusion, singular points and optimality | Q.orbit7_strict, Q.orbit7_is_singular_ball, Q.near3, Q.exact3, Q.radius3 |
| Fixed-spectrum failure and seven cuts | Rank15.projector, Rank15.full_failure, Rank15.all_cuts |
| Cutoff and full-rank obstruction | OrbitThreshold.cutoff, OrbitThreshold.robust, Rank15.costP, Rank15.blockPositive |
| S1 | Q.Noise.guarantee, Q.Noise.attainer, Q.Noise.sharp |
| S2 | Q.four, Q.energy4, Q.near4, Q.exact4, Q.radius4 |
| S3 | Rank15.Edges.signature_criterion, Rank15.family_iff, Rank15.half |

In Sec. V the paper uses K = I₁₆ − ww†/21. The integer matrix `Rank15.K` in `Rank15.lean` equals 21 times this K. The “Theorem 1” comment there refers to the rank-fifteen counterexample in the earlier standalone manuscript, now the lemma in Sec. V. In `Projection.lean`, `Rank15.P` equals the paper's K by `Rank15.p_formula`. The density matrix is `Rank15.P / 15`.

The cutoff theorem uses the normalized convex hull for each register, indexed by the number of qubits in excess of two. Its four-site slice is converted to the finite sum of product outer products used by the rank-fifteen library. The elementary spectrum comparison with the diagonal full-rank state is in the text. The perturbation parameter epsilon is an eigenvalue ratio. The parameter q in S1 is a white-noise fraction.

In S1 the Lean proof uses the ray (I + (x/7)(I − 8B))/8 with x = √(56P−7). It exhibits a state whose least sufficient q agrees with the least q sufficient for all states of that purity. The upper bound applies for all physical purities, and attainability is asserted on the closed interval [1/8, 2/9]. In S2 the code conditions on the first site by a permutation of factors. In S3 the signature assumption is expressed by a real invertible change of coordinates to one positive and three negative squares. The passage from eigenvalue counts to that representation uses the real spectral theorem. The special one-parameter criterion has no extra signature hypothesis beyond 0 < t < 4.

The audit in this revision used the pinned compiler, recompiling the affected modules with cached dependencies. It did not rebuild every dependency from scratch. Files in Checks/ record the selected theorem audit and exact arithmetic. No external peer review is implied.

## 中文说明

对任意三比特量子态，只要纯度不超过 $1/7$，经过任意全局幺正变换后仍然完全可分。这个常数不能再提高。特别地，从八维空间中去掉任意一条复直线，剩下七维空间的正交投影除以 7 就是完全可分态。

证明的关键是对所有三比特厄米块正算符建立 Frobenius 范数不超过迹的不等式。四比特的相应纯度阈值是 $11/168$。仓库中的秩十五反例在七种二分割下分别可分，却无法写成四方乘积态的凸组合。

[复算方法](#verification)列出了两组命令。Python 脚本检查具体常数、矩阵和分解，Lean 用于核对一般定理。上表列出定理名。S1 的最优白噪声比例在纯度区间 $[1/8,2/9]$ 内证明可达。S3 的一般判据要求正实系数和指定惯性指数，单参数结论适用于 $0<t<4$。

本项目为研究稿。ChatGPT 和 Codex 参与了数学推导、文献检索、Lean 证明、验证脚本编写、撰稿和翻译。
