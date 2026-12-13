# Global Refutation of the Dambrine-Kateb-Lamboley Conjecture for the Wentzell-Laplace Operator

Companion formal verification and manuscript repository for **Global Refutation of the Dambrine-Kateb-Lamboley Conjecture for the Wentzell-Laplace Operator, All-Dimension Local Maximality, and Fixed-Perimeter Breakdown**.

## Summary of Main Results

We resolve the isoperimetric conjecture of Dambrine, Kateb, and Lamboley (*Ann. Inst. H. Poincare C Anal. Non Lineaire* 33, 2016) on ball maximality for the first nontrivial Wentzell-Laplace eigenvalue $\lambda_{1,\beta}(\Omega)$ across all dimensions $d \ge 2$ and boundary diffusion parameters $\beta > 0$:

1. **Theorem 1.1 (Global refutation for smooth topological balls, all $d \ge 3$ and all $\beta > 0$):** For every $d \ge 3$ and every $\beta \in (0,\infty)$, there exists a $C^\infty$ domain $\Omega \subset \mathbb{R}^d$ diffeomorphic to $B_1$ with $|\Omega| = |B_1|$ and $\lambda_{1,\beta}(\Omega) > \lambda_{1,\beta}(B_1) = 1 + (d-1)\beta$. The proof combines an explicit $B_d$-symmetric thin-cross cavity $K_\eta$ of diverging polarization-to-volume ratio with an exponentially flared tunnel surgery ($\rho_\varepsilon(z) = \varepsilon e^{2\alpha(z-z_1)/(d-2)}$).
2. **Theorem 1.2 (Exact concentric spherical shell phase transition, all $d \ge 2$):** For concentric shells $\Omega_{r,R} = B_R \setminus \overline{B_r}$ with $R^d - r^d = 1$, shells beat the ball for small $r > 0$ if and only if $0 < \beta < (d+1)/2$, whereas $\lambda_{1,\beta}(\Omega_{r,R}) < \lambda_{1,\beta}(B_1)$ strictly for every $\beta \ge (d+1)/2$ and every $r \in (0,1)$. Without topological restriction, thin-cross cavities beat the ball for all $d \ge 2$ and all $\beta > 0$.
3. **Theorem 1.3 (All-dimension strict local maximality, all $d \ge 2$ and all $\beta \ge 0$):** Exact closed-form trace of the second shape derivative $\operatorname{Tr}(E_{B_1}(Y_\ell))$ as a sum of three manifestly negative terms for all $d \ge 2$, $\ell \ge 3$, and $\beta \ge 0$ (extending Dambrine-Kateb-Lamboley Theorem 1.7 from $d \in \{2,3\}$ to all $d \ge 2$ and correcting algebraic slips at $d = 2, 3$), with uniform $H^1(\mathbb{S}^{d-1})$-coercivity across mixed modes.
4. **Theorem 1.4 (Fixed-perimeter breakdown in $d = 2$, all $\beta > 0$):** Along the conformal family $\Phi'_{k,\varepsilon}(z) = I_0(\varepsilon)^{-1} e^{\varepsilon z^k}$ (strictly convex for $|\varepsilon| < 1/k$, univalent for $|\varepsilon| < \pi/2$, exact perimeter $2\pi$), $\left.\frac{d^2}{d\varepsilon^2}\right|_{\varepsilon=0}\lambda_{1,\beta}(\Omega_{k,\varepsilon}) = \frac{(k-1)((k-2)\beta - 1)}{k(k-2)(k\beta + 1)} > 0$ whenever $k > 2 + 1/\beta$.

## Verification Architecture

- **Exact rational Q verifier (`verify/verify_zero_float.py`):** Pure stdlib AST `(0, 0, 0)` zero-float exact rational and integer-polynomial certificates.
- **50-digit check (`verify/hp_check.py`):** Independent 50-digit `mpmath` verification of all formulas, sweeps, and Galerkin spectra.
- **Adversarial test suite (`tests/test_suite.py`):** `pytest -W error` positive checks and 6 adversarial negative controls.
- **Lean 4.36.0 formalization (`lean/WentzellIsoperimetric.lean`):** 26 constructive `Init`-only theorems (`-DwarningAsError=true`, axioms subset of `{propext, Quot.sound}`).
- **Manuscript (`paper/main.tex`, `paper/main.pdf`):** Complete self-contained proofs (0 LaTeX warnings, 0 overfull/underfull boxes).

## Reproducing All Checks

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -W error -v tests/test_suite.py
cd lean && lake build && lake env lean AuditAxioms.lean
```

## License

MIT License. See `LICENSE`.
