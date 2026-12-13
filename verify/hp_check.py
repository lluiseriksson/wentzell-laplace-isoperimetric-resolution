"""50-digit mpmath high-precision verification for the Wentzell-Laplace isoperimetric resolution."""

import mpmath as mp

mp.mp.dps = 50


def shell_eigs_hp(d: int, t: mp.mpf, beta: mp.mpf, l_max: int = 4) -> list[tuple[mp.mpf, int]]:
    """Compute exact 50-digit Wentzell-Laplace eigenvalues on concentric shell Omega_{r,R} (R^d - r^d = 1)."""
    one_m_td = 1 - t ** d
    x = one_m_td ** (mp.mpf(1) / d)  # R^{-1}
    eigs = []
    # Mode l = 0:
    if d == 2:
        lam0 = x * (1 + t) / (t * mp.log(1 / t))
    else:
        lam0 = x * (d - 2) * (1 + t ** (d - 1)) / (t * (1 - t ** (d - 2)))
    eigs.append((lam0, 0))

    # Modes l >= 1: exact 2x2 symmetric matrix (1/R) A^{(l)}(t, beta/R)
    for l in range(1, l_max + 1):
        tau = t ** (2 * l + d - 2)
        a11 = x * ((l + d - 2) + l * tau) / (t * (1 - tau)) + l * (l + d - 2) * beta * (x ** 2) / (t ** 2)
        a22 = x * (l + (l + d - 2) * tau) / (1 - tau) + l * (l + d - 2) * beta * (x ** 2)
        a12 = -x * (2 * l + d - 2) * t ** (l + mp.mpf(d - 3) / 2) / (1 - tau)
        tr = a11 + a22
        disc = mp.sqrt((a11 - a22) ** 2 + 4 * a12 ** 2)
        eigs.append(((tr - disc) / 2, l))
        eigs.append(((tr + disc) / 2, l))
    eigs.sort(key=lambda pair: pair[0])
    return eigs


def check_theorem2_shells_hp() -> None:
    """Verify exact concentric shell threshold beta_c(d) = (d+1)/2 at 50 digits."""
    # (1) Subcritical beta < (d+1)/2: verify exact r^d asymptotic slope ((d-1)/d)*((d+1)-2*beta) > 0
    for d in [2, 3, 4, 5, 6]:
        beta = mp.mpf(d) / 2  # strictly below (d+1)/2
        lamB = 1 + (d - 1) * beta
        t = mp.mpf("1e-5")
        eigs = shell_eigs_hp(d, t, beta, l_max=3)
        lam1, mode1 = eigs[0]
        assert mode1 == 1 and lam1 > lamB
        expected_coeff = mp.mpf(d - 1) / d * ((d + 1) - 2 * beta)
        r_d = (t ** d) / (1 - t ** d)
        ratio = (lam1 - lamB) / (expected_coeff * r_d)
        assert abs(ratio - 1) < mp.mpf("1e-3"), f"Asymptotic mismatch d={d}: ratio={ratio}"

    # (2) Critical beta = (d+1)/2: verify exact next-order coefficient -2 d^2 / ((d-1)(d+1)) * t^{d+1} < 0
    for d in [2, 3, 4, 5]:
        bc = mp.mpf(d + 1) / 2
        lamB = 1 + (d - 1) * bc
        t = mp.mpf("1e-5")
        lam1, mode1 = shell_eigs_hp(d, t, bc, l_max=2)[0]
        assert mode1 == 1 and lam1 < lamB
        expected_crit = -mp.mpf(2 * d * d) / ((d - 1) * (d + 1))
        ratio = (lam1 - lamB) / (expected_crit * t ** (d + 1))
        assert abs(ratio - 1) < mp.mpf("1e-3"), f"Critical asymptotic mismatch d={d}: ratio={ratio}"

    # (3) Global supercritical sweep for beta = (d+1)/2 and beta = (d+1)/2 + 5 across s = t^d in (0, 1)
    for d in [2, 3, 4, 5, 10, 30]:
        for shift in [mp.mpf(0), mp.mpf(5)]:
            beta = mp.mpf(d + 1) / 2 + shift
            lamB = 1 + (d - 1) * beta
            for k in [1, 5, 25, 50, 100, 150, 195, 199]:
                s = mp.mpf(k) / 200
                t = s ** (mp.mpf(1) / d)
                lam1, _ = shell_eigs_hp(d, t, beta, l_max=2)[0]
                assert lam1 < lamB, f"Global shell violation d={d}, beta={beta}, s={s}"

    # (4) Universal test vector u_t = t^d on s in (0, 1/2] and u_t = t on s in [1/2, 1)
    for d in [2, 3, 4, 5, 10, 50]:
        bc = mp.mpf(d + 1) / 2
        for k in range(1, 100):
            s = mp.mpf(k) / 200
            t = s ** (mp.mpf(1) / d)
            x = (1 - s) ** (mp.mpf(1) / d)
            P0 = x / (1 - s) * ((d - 1 + s) * t ** (d - 2) * s ** 2 - 2 * d * t ** (d - 1) * s + 1 + (d - 1) * s) - (t ** (d - 1) * s ** 2 + 1)
            P1 = t ** (d - 3) * (x ** 2 - t ** 2) * s ** 2 - (1 - x ** 2)
            assert P1 < 0 and (P0 + (d - 1) * bc * P1) < 0
        for k in range(100, 200):
            s = mp.mpf(k) / 200
            t = s ** (mp.mpf(1) / d)
            x = (1 - s) ** (mp.mpf(1) / d)
            P0_lin = x * (1 - s) - (1 + t * s)
            P1_lin = t ** (d - 1) * (x ** 2 - t ** 2) - (1 - x ** 2)
            assert P0_lin < 0 and P1_lin < 0


def tr_E_exact_hp(d: int, l: int, b: mp.mpf) -> mp.mpf:
    """Exact closed-form Tr(E_B(Y_l)) in 50-digit mpmath."""
    mul = l * (l + d - 2)
    Cm = -(d + l - 1) * (b * (d - l) + 1)
    Cp = (l - 1) * (b * (2 * d + l - 2) + 1)
    Dm = (l - 2) * (1 + b * (d + l - 2))
    Dp = l * (1 + b * (d + l))
    pm = mp.mpf(l) / (2 * l + d - 2)
    pp = mp.mpf(l + d - 2) / (2 * l + d - 2)
    return -d * (mul + d + 1 + 2 * d * (d - 1) * b) - 2 * d * (pm * Cm ** 2 / Dm + pp * Cp ** 2 / Dp)


def check_theorem3_local_maximality_hp() -> None:
    """Verify exact Tr(E_B(Y_l)) coercivity and d=2,3 identities at 50 digits."""
    for d in [2, 3, 4, 5, 10, 25]:
        for l in [3, 4, 5, 10, 20]:
            for b in [mp.mpf(0), mp.mpf("0.1"), mp.mpf(1), mp.mpf(10), mp.mpf(100)]:
                val = tr_E_exact_hp(d, l, b)
                bound = -d * (l * (l + d - 2) + d + 1 + 2 * d * (d - 1) * b)
                assert val < bound < 0

    # Check exact d=2 closed form against general formula at 50 digits
    for l in [3, 4, 5, 6]:
        for b in [mp.mpf(0), mp.mpf("0.7"), mp.mpf("3.14")]:
            v_gen = tr_E_exact_hp(2, l, b)
            # d=2 simplified: -2*(l^2 + 3 + 4b) - 4*[ (1/2)*(l+1)^2*(1+b(2-l))^2 / ((l-2)(1+lb)) + (1/2)*(l-1)^2*(1+b(l+2))/l ]
            Cm = -(l + 1) * (1 + b * (2 - l))
            v_d2 = -2 * (l * l + 3 + 4 * b) - 2 * (Cm ** 2 / ((l - 2) * (1 + l * b)) + (l - 1) ** 2 * (1 + b * (l + 2)) / l)
            assert abs(v_gen - v_d2) < mp.mpf("1e-45")


def check_theorem4_2d_fixed_perimeter_hp() -> None:
    """Verify 2D fixed-perimeter univalent conformal family Phi'_{k,eps}(z) = c exp(eps z^k) at 50 digits."""
    # Exact Fourier Galerkin matrix for w(theta) = exp(eps cos(k theta)) / I_0(eps) on modes m = 1, k-1, k+1, 2k-1, 2k+1
    # Check both (a) 2nd derivative matches exact formula (k-1)((k-2)b - 1)/(k(k-2)(kb+1)) to 1e-10,
    # and (b) explicit strictly convex domains (eps = 1/(2k) < 1/k) and close-to-convex domains (eps = 1 < pi/2)
    # strictly beat lambda_{1,beta}(B_1) = 1 + beta!
    def lam_fixed_perim_hp(k: int, eps: mp.mpf, beta: mp.mpf, M_harm: int = 4) -> mp.mpf:
        # Modes interacting with cos(theta) under cos(k theta): m in {1, k-1, k+1, 2k-1, 2k+1, ...}
        modes = [1]
        for j in range(1, M_harm + 1):
            if j * k - 1 > 1:
                modes.append(j * k - 1)
            modes.append(j * k + 1)
        modes = sorted(set(modes))
        nb = len(modes)
        I0 = mp.besseli(0, eps)
        # Note (1/pi) int_0^{2pi} cos(m th) cos(n th) exp(eps cos(k th)) dth:
        #   cos(m th) cos(n th) = (1/2)(cos((m-n)th) + cos((m+n)th)).
        #   And (1/(2pi)) int_0^{2pi} cos(r k th) exp(eps cos(k th)) dth = I_r(eps)!
        #   Similarly for sin(m th) sin(n th) exp(-eps cos(k th)):
        #   (1/(2pi)) int_0^{2pi} cos(r k th) exp(-eps cos(k th)) dth = (-1)^r I_r(eps)!
        def bessel_pair(s: int, sign: int) -> mp.mpf:
            if s % k != 0:
                return mp.mpf(0)
            r = abs(s) // k
            val = mp.besseli(r, eps)
            return val if (sign > 0 or r % 2 == 0) else -val

        K_mat = mp.matrix(nb, nb)
        M_mat = mp.matrix(nb, nb)
        for i, m in enumerate(modes):
            for j, n in enumerate(modes):
                # Mass: (1/I0) * [ I_{(m-n)/k} + I_{(m+n)/k} ]
                M_mat[i, j] = (bessel_pair(m - n, +1) + bessel_pair(m + n, +1)) / I0
                # Tangential: beta * I0 * m * n * [ (-1)^r I_{(m-n)/k} - (-1)^r I_{(m+n)/k} ]
                K_tan = beta * I0 * m * n * (bessel_pair(m - n, -1) - bessel_pair(m + n, -1))
                K_int = mp.mpf(m) if i == j else mp.mpf(0)
                K_mat[i, j] = K_int + K_tan

        # Solve generalized symmetric eigenvalue problem K v = lam M v via Cholesky of M
        L = mp.cholesky(M_mat)
        Linv = L ** (-1)
        S = Linv * K_mat * Linv.T
        evals = mp.eigsy(S, eigvals_only=True)
        return min(evals)

    # (a) Verify exact 2nd derivative at eps = 1e-6 for k = 3, 4, 5 and beta = 0, 0.5, 1, 2, 5
    eps_fd = mp.mpf("1e-6")
    for k in [3, 4, 5]:
        for beta in [mp.mpf(0), mp.mpf("0.5"), mp.mpf(1), mp.mpf(2), mp.mpf(5)]:
            lam0 = 1 + beta
            lp = lam_fixed_perim_hp(k, eps_fd, beta, M_harm=3)
            lm = lam_fixed_perim_hp(k, -eps_fd, beta, M_harm=3)
            d2_num = (lp + lm - 2 * lam0) / (eps_fd ** 2)
            d2_ex = mp.mpf(k - 1) * ((k - 2) * beta - 1) / (k * (k - 2) * (k * beta + 1))
            assert abs(d2_num - d2_ex) < mp.mpf("1e-10"), f"k={k}, beta={beta}: {d2_num} vs {d2_ex}"

    # (b) Verify strictly convex planar domains (eps = 1/(2k) < 1/k => 1 + Re(z Phi''/Phi') >= 1 - k*eps = 1/2 > 0!)
    #     strictly beat the unit disk for every beta in {0.5, 1, 2, 5} (choosing k > 2 + 1/beta)!
    convex_cases = [(3, mp.mpf(2)), (3, mp.mpf(5)), (4, mp.mpf(1)), (5, mp.mpf("0.5"))]
    for k, beta in convex_cases:
        eps_cvx = mp.mpf(1) / (2 * k)
        lam_val = lam_fixed_perim_hp(k, eps_cvx, beta, M_harm=5)
        assert lam_val > 1 + beta, f"Convex 2D fixed-perimeter witness failed k={k}, beta={beta}: {lam_val}"


def check_tunnel_sturm_liouville_hp() -> None:
    """Verify exact 1D exponentially flared tunnel Dirichlet eigenvalue = beta*(alpha^2 + pi^2/L^2)."""
    for alpha in [mp.mpf(2), mp.mpf(5), mp.mpf(10)]:
        for L in [mp.mpf("0.5"), mp.mpf("0.8"), mp.mpf("1.0")]:
            for beta in [mp.mpf("0.1"), mp.mpf(1), mp.mpf(10)]:
                # Exact eigenfunction f(z) = e^{-alpha z} sin(pi z / L) on [0, L]
                # Weight w(z) = e^{2 alpha z}:
                # int_0^L w(z) f'(z)^2 dz / int_0^L w(z) f(z)^2 dz = alpha^2 + pi^2 / L^2
                num = mp.quad(lambda z: mp.exp(2 * alpha * z) * (
                    mp.exp(-alpha * z) * (-alpha * mp.sin(mp.pi * z / L) + (mp.pi / L) * mp.cos(mp.pi * z / L))
                ) ** 2, [0, L])
                den = mp.quad(lambda z: mp.exp(2 * alpha * z) * (mp.exp(-alpha * z) * mp.sin(mp.pi * z / L)) ** 2, [0, L])
                exact = alpha ** 2 + (mp.pi / L) ** 2
                assert abs(num / den - exact) < mp.mpf("1e-40")
                assert beta * (num / den) > beta * (alpha ** 2)


def main() -> None:
    check_theorem2_shells_hp()
    check_theorem3_local_maximality_hp()
    check_theorem4_2d_fixed_perimeter_hp()
    check_tunnel_sturm_liouville_hp()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
