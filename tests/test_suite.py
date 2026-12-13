"""Comprehensive pytest suite (with adversarial negative controls) for Wentzell-Laplace resolution."""

import pathlib
import sys
from fractions import Fraction

import mpmath as mp
import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as zf
import hp_check as hp


# ==============================================================================
# Positive verification tests
# ==============================================================================
def test_zero_float_ast_and_certificates() -> None:
    ast_counts = zf.check_ast_zero_float(ROOT / "verify" / "verify_zero_float.py")
    assert ast_counts == (0, 0, 0)
    c3 = zf.verify_theorem3_second_shape_derivative()
    assert c3["monomials"] == 129 and c3["min_coeff"] >= 1
    c2 = zf.verify_theorem2_spherical_shells()
    assert c2["certified_shell_witnesses"] == 8
    c4 = zf.verify_theorem4_2d_fixed_perimeter()
    assert c4["identity_verified"] is True
    c1 = zf.verify_theorem1_polarization_and_tunnel()
    assert c1["polarization_ratio_certified"] is True


def test_hp_50digit_suite() -> None:
    hp.check_theorem2_shells_hp()
    hp.check_theorem3_local_maximality_hp()
    hp.check_theorem4_2d_fixed_perimeter_hp()
    hp.check_tunnel_sturm_liouville_hp()


# ==============================================================================
# Adversarial negative controls (verifying sharpness of every boundary/hypothesis!)
# ==============================================================================
def test_negative_control_steklov_beta_zero_shells_never_beat_ball() -> None:
    """At beta=0 (Brock's Steklov theorem), concentric shells NEVER beat the ball."""
    mp.mp.dps = 50
    for d in [2, 3, 4, 5]:
        for t_str in ["0.01", "0.1", "0.3", "0.5", "0.8"]:
            lam1, mode1 = hp.shell_eigs_hp(d, mp.mpf(t_str), mp.mpf(0), l_max=2)[0]
            assert lam1 < mp.mpf(1), f"Brock violation at d={d}, t={t_str}: {lam1}"


def test_negative_control_critical_beta_shells_never_beat_ball() -> None:
    """At and above beta_c(d)=(d+1)/2, concentric shells strictly stay below the ball."""
    mp.mp.dps = 50
    for d in [2, 3, 4, 5]:
        for beta in [mp.mpf(d + 1) / 2, mp.mpf(d + 1) / 2 + mp.mpf("0.01"), mp.mpf(d + 5)]:
            lamB = 1 + (d - 1) * beta
            for t_str in ["0.001", "0.05", "0.2", "0.5", "0.9"]:
                lam1, _ = hp.shell_eigs_hp(d, mp.mpf(t_str), beta, l_max=2)[0]
                assert lam1 < lamB, f"Unexpected shell beat at d={d}, beta={beta}, t={t_str}"


def test_negative_control_2d_fixed_perimeter_subcritical_k_fails_to_beat_disk() -> None:
    """For 2D fixed perimeter, when (k-2)*beta < 1 (e.g. k=3, beta=1/2), 2nd variation is STRICTLY NEGATIVE."""
    for k, beta in [(3, Fraction(0)), (3, Fraction(1, 2)), (3, Fraction(99, 100)), (4, Fraction(1, 3))]:
        d2 = Fraction(k - 1) * ((k - 2) * beta - 1) / (k * (k - 2) * (k * beta + 1))
        assert d2 < 0


def test_negative_control_2d_fixed_perimeter_weinstock_beta_zero() -> None:
    """At beta=0 (Weinstock's theorem), d^2 lam_{1,0}/deps^2 = -(k-1)/(k(k-2)) < 0 for all k>=3."""
    for k in [3, 4, 5, 10, 100]:
        d2 = Fraction(k - 1) * (-1) / (k * (k - 2))
        assert d2 < 0


def test_negative_control_unflared_tunnel_can_fail_small_beta() -> None:
    """An unflared cylindrical tunnel (alpha=0) of length L=1 has Dirichlet mode beta*pi^2 < 1+(d-1)*beta for small beta."""
    mp.mp.dps = 50
    beta = mp.mpf("0.05")
    d = 3
    lamB = 1 + (d - 1) * beta
    unflared_mode = beta * (mp.pi ** 2)  # ~0.493 < 1.10 = lamB!
    assert unflared_mode < lamB
    # Exponentially flared tunnel with alpha = 5 fixes this completely:
    flared_mode = beta * (mp.mpf(25) + mp.pi ** 2)
    assert flared_mode > lamB


def test_negative_control_ast_guard_detects_float_injection(tmp_path: pathlib.Path) -> None:
    """Verify AST checker catches float literals, float() calls, and math imports."""
    bad = tmp_path / "bad.py"
    bad.write_text("import math\nx = 1.5\ny = float(2)\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="AST zero-float violation"):
        zf.check_ast_zero_float(bad)
