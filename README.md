# Full separability of qubit hyperplane projectors and the sharp three-qubit purity threshold

[中文说明](#中文说明)

How mixed must a three-qubit state be to guarantee full separability, even after an arbitrary global unitary transformation?

For a density matrix $\rho$, the sharp purity threshold is **$1/7$**. If $\operatorname{Tr}(\rho^2)\le 1/7$, the state is absolutely fully separable. No larger threshold works for every state. In particular, for every unit vector $\psi$, the normalized rank-seven projector $(I_8-|\psi\rangle\langle\psi|)/7$ is fully separable.

The key inequality holds for every Hermitian three-qubit operator $W$ with nonnegative expectation on all product vectors.

$$
\lVert W\rVert_F \le \operatorname{Tr} W.
$$

The corresponding largest Frobenius ball of fully separable states centered at $I_8/8$ has radius $1/\sqrt{56}$.

For four qubits, the sharp purity threshold is $11/168$. A normalized rank-15 projector can be separable across all seven bipartitions and still fail to be fully separable. Among registers of two or more qubits, only those with two or three qubits have the property that every normalized hyperplane projector is fully separable.

## 中文说明

三比特量子态的纯度低到什么程度，才能保证它在任意全局幺正变换后仍然完全可分？

答案是**纯度不超过 $1/7$**。这是对所有三比特态都成立的最优保证。特别地，在八维复空间中任取一个七维子空间，将其正交投影除以 7，得到的量子态一定完全可分。

证明的关键是，任意三比特厄米块正算符的 Frobenius 范数都不超过它的迹。由此得到，以最大混合态 $I_8/8$ 为中心的最大完全可分球的 Frobenius 半径为 $1/\sqrt{56}$。

四比特的最优纯度阈值为 $11/168$。存在一个归一化的秩十五投影，在全部七种二分割下都可分，却不能写成四方乘积态的凸组合。因此，在至少含两个量子比特的系统中，只有二比特和三比特系统的所有归一化超平面投影都完全可分。

---

Research summary. OpenAI ChatGPT and Codex assisted with the derivations, literature searches, Lean proofs, verification scripts, writing and translation. No external peer review is claimed.
