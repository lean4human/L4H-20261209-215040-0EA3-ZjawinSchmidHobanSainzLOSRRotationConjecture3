# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zjawin–Schmid–Hoban–Sainz Conjecture 3 on LOSR conversion of controlled-rotation channel assemblages

## Original statement

    Let $\mathcal I^\theta=\{\mathcal I^\theta_{a|x}\}_{a,x\in\{0,1\}}$ be the qubit channel assemblage from §2.3.1, with $\theta\in(0,\pi/2]$. Alice and Bob share $\rho_{AB}=|\phi\rangle\langle\phi|$ for $|\phi\rangle=(|00\rangle+|11\rangle)/\sqrt{2}$. On Bob's control qubit $B$ and input qubit $B_{\mathrm{in}}$, let
    $$
    U_\theta=\begin{pmatrix}\cos(\theta/2)&-\sin(\theta/2)\\ \sin(\theta/2)&\cos(\theta/2)\end{pmatrix},\qquad
    C_\theta=|0\rangle\langle0|_B\otimes I+|1\rangle\langle1|_B\otimes U_\theta.
    $$
    Write $G_\theta=I_A\otimes C_\theta$. Alice uses $M_{a|0}=(I+(-1)^a\sigma_z)/2$ and $M_{a|1}=(I+(-1)^a\sigma_x)/2$, with $\sigma_z$ and $\sigma_x$ the Pauli matrices. The branches are
    $$
    \mathcal I^\theta_{a|x}(X)=\operatorname{Tr}_A\!\left[(M_{a|x}\otimes I_{B_{\mathrm{out}}})\operatorname{Tr}_B\!\left(G_\theta(\rho_{AB}\otimes X)G_\theta^\dagger\right)\right].
    $$
    For every pair $\theta_1,\theta_2\in(0,\pi/2]$, is conversion from $\mathcal I^{\theta_1}$ to $\mathcal I^{\theta_2}$ by local operations and shared randomness (LOSR) possible if and only if $\theta_1\ge\theta_2$?

## Source or original work

    Beata Zjawin, David Schmid, Matty J. Hoban, and Ana Belén Sainz. The resource theory of nonclassicality of channel assemblages. Quantum 7, 1134 (2023). DOI 10.22331/q-2023-10-10-1134. arXiv:2209.10177v3, §2.3.1, Conjecture 3, p. 11. The controlled y rotation and the family are on p. 10, Eq. (10) and display (11). The LOSR rule is on p. 8, §2.2, Eq. (5).

## Definitions and assumptions

    Use the LOSR conversion of Eq. (5). For a source assemblage $\mathcal I$ and a target $\mathcal J$, choose a finite shared random variable $\lambda$ with distribution $p_\lambda$, and for each $\lambda$ a conditional distribution $q_\lambda(a',x\mid a,x')$ on $(a',x)$ given $(a,x')$. Its marginal $\sum_{a'}q_\lambda(a',x\mid a,x')$ is independent of $a$. Bob chooses a finite-dimensional quantum memory $S$ and two completely positive trace-preserving maps for each $\lambda$, a pre-processing map $E_\lambda$ from the new input qubit to the old input qubit with memory $S$, and a post-processing map $F_\lambda$ from the old output qubit with memory $S$ to the new output qubit. Conversion means
    $$
    \mathcal J_{a'|x'}(X)=\sum_{\lambda,a,x}p_\lambda q_\lambda(a',x\mid a,x')F_\lambda\!\left((\mathcal I_{a|x}\otimes\mathrm{id}_S)(E_\lambda(X))\right)
    $$
    for every $a',x'\in\{0,1\}$ and every complex $2\times2$ matrix $X$.
