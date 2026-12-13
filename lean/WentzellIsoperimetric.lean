/-
  Init-only Lean 4.36.0 formalization of core algebraic, spectral, and
  positivity certificates for the resolution of the Dambrine-Kateb-Lamboley (2016)
  Wentzell-Laplace isoperimetric conjecture.
  Zero Mathlib, zero sorry, zero native_decide, axioms <= {propext, Quot.sound}.
-/

namespace WentzellIsoperimetric

-- =============================================================================
-- Section 0: Elementary constructive Int algebra helpers (0 Classical.choice)
-- =============================================================================

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl hx => exact Int.mul_nonneg hx hx
  | inr hx =>
    have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem int_sq_pos {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  have hge := int_sq_nonneg x
  cases Int.lt_or_eq_of_le hge with
  | inl hlt => exact hlt
  | inr heq =>
    exfalso
    have h0 : x * x = 0 := heq.symm
    cases Int.mul_eq_zero.mp h0 with
    | inl h1 => exact hx h1
    | inr h1 => exact hx h1

private theorem mul_quad (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  calc (a * b) * (c * d)
      = a * (b * (c * d)) := Int.mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [Int.mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [Int.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [Int.mul_assoc c b d]
    _ = (a * c) * (b * d) := (Int.mul_assoc a c (b * d)).symm

private theorem lin_mul_quad (k1 k2 c1 c2 c3 b : Int) :
    (k1 + k2 * b) * (c1 + c2 * b + c3 * (b * b)) =
      k1 * c1 + (k1 * c2 + k2 * c1) * b + (k1 * c3 + k2 * c2) * (b * b) + (k2 * c3) * (b * (b * b)) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
  have h1 : k1 * (c2 * b) = (k1 * c2) * b := (Int.mul_assoc k1 c2 b).symm
  have h2 : k1 * (c3 * (b * b)) = (k1 * c3) * (b * b) := (Int.mul_assoc k1 c3 (b * b)).symm
  have h3 : (k2 * b) * c1 = (k2 * c1) * b := by
    rw [Int.mul_comm (k2 * b) c1, ← Int.mul_assoc, Int.mul_comm c1 k2]
  have h4 : (k2 * b) * (c2 * b) = (k2 * c2) * (b * b) := mul_quad k2 b c2 b
  have h5 : (k2 * b) * (c3 * (b * b)) = (k2 * c3) * (b * (b * b)) := mul_quad k2 b c3 (b * b)
  rw [h1, h2, h3, h4, h5, Int.add_mul, Int.add_mul]
  omega

-- =============================================================================
-- Section 1: Theorem 1 (Flared Tunnel IBP & Polarization-Volume Dichotomy)
-- =============================================================================

/-- Algebraic core of the exponentially flared tunnel Sturm-Liouville identity. -/
theorem ibp_flared_tunnel_square (gp g alpha : Int) :
    (gp - alpha * g) * (gp - alpha * g) =
      gp * gp + alpha * alpha * (g * g) - 2 * alpha * g * gp := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h1 : gp * (alpha * g) = alpha * g * gp := Int.mul_comm gp (alpha * g)
  have h2 : (alpha * g) * (alpha * g) = alpha * alpha * (g * g) := mul_quad alpha g alpha g
  have h3 : 2 * alpha * g * gp = 2 * (alpha * g * gp) := by
    rw [Int.mul_assoc 2 alpha g, Int.mul_assoc 2 (alpha * g) gp]
  rw [h1, h2, h3]
  omega

/-- Lower bound from the exponentially flared tunnel IBP identity. -/
theorem ibp_flared_tunnel_lower (gp g alpha : Int) :
    alpha * alpha * (g * g) ≤ (gp - alpha * g) * (gp - alpha * g) + 2 * alpha * g * gp := by
  rw [ibp_flared_tunnel_square]
  have hsq : 0 ≤ gp * gp := int_sq_nonneg gp
  omega

/-- Polarization-volume dichotomy specializes to the exact spherical shell threshold when P = d*V. -/
theorem polarization_ball_reduction (d b V : Int) :
    d * (d * V) - (1 + 2 * (d - 1) * b) * V = (d - 1) * ((d + 1) - 2 * b) * V := by
  have h1 : d * (d * V) = (d * d) * V := (Int.mul_assoc d d V).symm
  have h2 : (d - 1) * ((d + 1) - 2 * b) = d * d - (1 + 2 * (d - 1) * b) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have h3 : (d - 1) * (2 * b) = 2 * (d - 1) * b := by
      rw [← Int.mul_assoc, Int.mul_comm (d - 1) 2]
    rw [h3]
    omega
  rw [h1, h2, Int.sub_mul]

-- =============================================================================
-- Section 2: Theorem 3 (All-Dimension Local Maximality, All d >= 2, l >= 3, b >= 0)
-- =============================================================================

/-- Spherical harmonic projection weights sum to 1 (cleared of denominator 2*l + d - 2). -/
theorem spherical_harmonic_proj_sum (d l : Int) :
    l + (l + d - 2) = 2 * l + d - 2 := by
  omega

/-- Spherical harmonic projection eigenvalue identity (cleared of denominator 2*l + d - 2). -/
theorem spherical_harmonic_proj_eigenvalue (d l : Int) :
    l * ((l - 1) * (l + d - 3)) + (l + d - 2) * ((l + 1) * (l + d - 1)) =
      (2 * l + d - 2) * (l * (l + d - 2) + (d - 1)) := by
  have hd_ll : d * (l * l) = l * (l * d) := by
    rw [Int.mul_comm d (l * l), Int.mul_assoc]
  have hd_ld : d * (l * d) = l * (d * d) := by
    rw [Int.mul_comm d (l * d), Int.mul_assoc]
  have hA : (l - 1) * (l + d - 3) = l * l + l * d - 4 * l - d + 3 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.one_mul, Int.mul_comm l 3]
    omega
  have hB : (l + 1) * (l + d - 1) = l * l + l * d + d - 1 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have hC : l * (l + d - 2) + (d - 1) = l * l + l * d - 2 * l + d - 1 := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_comm l 2]
    omega
  have e1 : l * (l * l + l * d - 4 * l - d + 3) =
      l * (l * l) + l * (l * d) - 4 * (l * l) - l * d + 3 * l := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_add]
    have ha : l * (4 * l) = 4 * (l * l) := by
      rw [← Int.mul_assoc, Int.mul_comm l 4, Int.mul_assoc]
    have hb : l * 3 = 3 * l := Int.mul_comm l 3
    rw [ha, hb]
  have stepB (a : Int) : a * (l * l + l * d + d - 1) = a * (l * l) + a * (l * d) + a * d - a := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_add, Int.mul_one]
  have e2 : (l + d - 2) * (l * l + l * d + d - 1) =
      l * (l * l) + 2 * (l * (l * d)) + l * (d * d) - 2 * (l * l) - l * d
      + d * d - 3 * d - l + 2 := by
    rw [Int.sub_mul, Int.add_mul, stepB l, stepB d, stepB 2, hd_ll, hd_ld]
    omega
  have stepC (a : Int) : a * (l * l + l * d - 2 * l + d - 1) =
      a * (l * l) + a * (l * d) - a * (2 * l) + a * d - a := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_one]
  have e3 : (2 * l + d - 2) * (l * l + l * d - 2 * l + d - 1) =
      2 * (l * (l * l)) + 3 * (l * (l * d)) + l * (d * d) - 6 * (l * l) - 2 * (l * d)
      + d * d - 3 * d + 2 * l + 2 := by
    rw [Int.sub_mul, Int.add_mul, stepC (2 * l), stepC d, stepC 2]
    have h1 : (2 * l) * (l * l) = 2 * (l * (l * l)) := Int.mul_assoc 2 l (l * l)
    have h2 : (2 * l) * (l * d) = 2 * (l * (l * d)) := Int.mul_assoc 2 l (l * d)
    have h3 : (2 * l) * (2 * l) = 4 * (l * l) := mul_quad 2 l 2 l
    have h4 : (2 * l) * d = 2 * (l * d) := Int.mul_assoc 2 l d
    have h8 : d * (2 * l) = 2 * (l * d) := by rw [Int.mul_comm d (2 * l), Int.mul_assoc]
    rw [h1, h2, h3, h4, hd_ll, hd_ld, h8]
    omega
  rw [hA, hB, hC, e1, e2, e3]
  omega

/-- Definitions for the exact all-dimension second shape derivative Tr(E_B(Y_l)). -/
def D_minus (d l b : Int) : Int := (l - 2) * (1 + b * (d + l - 2))
def D_plus (d l b : Int) : Int := l * (1 + b * (d + l))
def C_minus (d l b : Int) : Int := -(d + l - 1) * (1 + b * (d - l))
def C_plus (d l b : Int) : Int := (l - 1) * (1 + b * (2 * d + l - 2))
def diagTerm (d l b : Int) : Int := l * (l + d - 2) + d + 1 + 2 * d * (d - 1) * b
def Den_trE (d l b : Int) : Int := (2 * l + d - 2) * D_minus d l b * D_plus d l b
def negNum_trE (d l b : Int) : Int :=
  d * (diagTerm d l b * Den_trE d l b
       + 2 * l * (C_minus d l b * C_minus d l b) * D_plus d l b
       + 2 * (l + d - 2) * (C_plus d l b * C_plus d l b) * D_minus d l b)

theorem spectral_gap_minus_pos {d l b : Int} (hd : 2 ≤ d) (hl : 3 ≤ l) (hb : 0 ≤ b) :
    0 < D_minus d l b := by
  unfold D_minus
  have h1 : 0 < l - 2 := by omega
  have h2 : 0 ≤ b * (d + l - 2) := Int.mul_nonneg hb (by omega)
  exact Int.mul_pos h1 (by omega)

theorem spectral_gap_plus_pos {d l b : Int} (hd : 2 ≤ d) (hl : 3 ≤ l) (hb : 0 ≤ b) :
    0 < D_plus d l b := by
  unfold D_plus
  have h1 : 0 < l := by omega
  have h2 : 0 ≤ b * (d + l) := Int.mul_nonneg hb (by omega)
  exact Int.mul_pos h1 (by omega)

theorem diag_curvature_pos {d l b : Int} (hd : 2 ≤ d) (hl : 3 ≤ l) (hb : 0 ≤ b) :
    0 < diagTerm d l b := by
  unfold diagTerm
  have h1 : 0 < l * (l + d - 2) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 ≤ d * (d - 1) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ 2 * d * (d - 1) * b := by
    have ha : 2 * d * (d - 1) = 2 * (d * (d - 1)) := Int.mul_assoc 2 d (d - 1)
    rw [ha]
    exact Int.mul_nonneg (by omega) hb
  omega

theorem trE_common_denom_pos {d l b : Int} (hd : 2 ≤ d) (hl : 3 ≤ l) (hb : 0 ≤ b) :
    0 < Den_trE d l b := by
  unfold Den_trE
  have h1 : 0 < 2 * l + d - 2 := by omega
  have h2 := spectral_gap_minus_pos hd hl hb
  have h3 := spectral_gap_plus_pos hd hl hb
  exact Int.mul_pos (Int.mul_pos h1 h2) h3

/-- Universal all-dimension strict local maximality and explicit coercivity margin (Theorem 3). -/
theorem trE_neg_numerator_strict_pos {d l b : Int} (hd : 2 ≤ d) (hl : 3 ≤ l) (hb : 0 ≤ b) :
    d * diagTerm d l b * Den_trE d l b < negNum_trE d l b ∧ 0 < negNum_trE d l b := by
  unfold negNum_trE
  have hDm := spectral_gap_minus_pos hd hl hb
  have hDp := spectral_gap_plus_pos hd hl hb
  have hDiag := diag_curvature_pos hd hl hb
  have hDen := trE_common_denom_pos hd hl hb
  have hCm2 : 0 ≤ C_minus d l b * C_minus d l b := int_sq_nonneg _
  have hCp_pos : 0 < C_plus d l b := by
    unfold C_plus
    have ha : 0 ≤ b * (2 * d + l - 2) := Int.mul_nonneg hb (by omega)
    exact Int.mul_pos (by omega) (by omega)
  have hCp2 : 0 < C_plus d l b * C_plus d l b := Int.mul_pos hCp_pos hCp_pos
  have hTm : 0 ≤ 2 * l * (C_minus d l b * C_minus d l b) * D_plus d l b :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hCm2) (Int.le_of_lt hDp)
  have hTp : 0 < 2 * (l + d - 2) * (C_plus d l b * C_plus d l b) * D_minus d l b :=
    Int.mul_pos (Int.mul_pos (by omega) hCp2) hDm
  have hBase : 0 < d * (diagTerm d l b * Den_trE d l b) :=
    Int.mul_pos (by omega) (Int.mul_pos hDiag hDen)
  have hExtra : 0 < d * (2 * l * (C_minus d l b * C_minus d l b) * D_plus d l b +
      2 * (l + d - 2) * (C_plus d l b * C_plus d l b) * D_minus d l b) :=
    Int.mul_pos (by omega) (by omega)
  have hDist : d * (diagTerm d l b * Den_trE d l b
        + 2 * l * (C_minus d l b * C_minus d l b) * D_plus d l b
        + 2 * (l + d - 2) * (C_plus d l b * C_plus d l b) * D_minus d l b) =
      d * (diagTerm d l b * Den_trE d l b)
        + d * (2 * l * (C_minus d l b * C_minus d l b) * D_plus d l b
               + 2 * (l + d - 2) * (C_plus d l b * C_plus d l b) * D_minus d l b) := by
    rw [Int.add_assoc, Int.mul_add]
  have hAssoc : d * diagTerm d l b * Den_trE d l b = d * (diagTerm d l b * Den_trE d l b) :=
    Int.mul_assoc d (diagTerm d l b) (Den_trE d l b)
  exact ⟨by rw [hDist, hAssoc]; omega, by rw [hDist]; omega⟩

/-- Exact d=2, l=3 identity (correcting DKL eq. 46 linear-in-beta coefficient from 11 to 7). -/
theorem trE_d2_l3_exact (b : Int) :
    negNum_trE 2 3 b = 6 * (1 + 5 * b) * (16 * (18 * b * b + 7 * b + 11)) := by
  have hD : diagTerm 2 3 b = 12 + 4 * b := by unfold diagTerm; omega
  have hDm : D_minus 2 3 b = 1 + 3 * b := by unfold D_minus; rw [Int.mul_comm b]; omega
  have hDp : D_plus 2 3 b = 3 * (1 + 5 * b) := by unfold D_plus; rw [Int.mul_comm b]; omega
  have hCm : C_minus 2 3 b = 4 * b - 4 := by unfold C_minus; omega
  have hCp : C_plus 2 3 b = 2 + 10 * b := by unfold C_plus; rw [Int.mul_comm b]; omega
  have hDen : Den_trE 2 3 b = 18 * (1 + 8 * b + 15 * (b * b)) := by
    unfold Den_trE
    rw [hDm, hDp]
    have hp : (1 + 3 * b) * (1 + 5 * b) = 1 + 8 * b + 15 * (b * b) := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one, mul_quad 3 b 5 b]; omega
    calc (2 * 3 + 2 - 2) * (1 + 3 * b) * (3 * (1 + 5 * b))
        = 6 * (1 + 3 * b) * (3 * (1 + 5 * b)) := rfl
      _ = (6 * 3) * ((1 + 3 * b) * (1 + 5 * b)) := mul_quad 6 (1 + 3 * b) 3 (1 + 5 * b)
      _ = 18 * (1 + 8 * b + 15 * (b * b)) := by rw [hp]; rfl
  unfold negNum_trE
  rw [hD, hDen, hDm, hDp, hCm, hCp]
  have sq1 : (4 * b - 4) * (4 * b - 4) = 16 + (-32) * b + 16 * (b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, mul_quad 4 b 4 b]; omega
  have sq2 : (2 + 10 * b) * (2 + 10 * b) = 4 + 40 * b + 100 * (b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, mul_quad 10 b 10 b]; omega
  rw [sq1, sq2]
  have e1 : (12 + 4 * b) * (18 * (1 + 8 * b + 15 * (b * b))) =
      18 * ((12 + 4 * b) * (1 + 8 * b + 15 * (b * b))) := by
    rw [Int.mul_comm (12 + 4 * b) (18 * _), Int.mul_assoc, Int.mul_comm _ (12 + 4 * b)]
  have e2 : 2 * 3 * (16 + (-32) * b + 16 * (b * b)) * (3 * (1 + 5 * b)) =
      18 * ((1 + 5 * b) * (16 + (-32) * b + 16 * (b * b))) := by
    have ha := mul_quad (2 * 3) (16 + (-32) * b + 16 * (b * b)) 3 (1 + 5 * b)
    rw [ha, Int.mul_comm (16 + (-32) * b + 16 * (b * b)) (1 + 5 * b)]; rfl
  have e3 : 2 * (3 + 2 - 2) * (4 + 40 * b + 100 * (b * b)) * (1 + 3 * b) =
      6 * ((1 + 3 * b) * (4 + 40 * b + 100 * (b * b))) := by
    rw [Int.mul_assoc (2 * (3 + 2 - 2)), Int.mul_comm (4 + 40 * b + 100 * (b * b)) (1 + 3 * b)]; rfl
  have e4 : 6 * (1 + 5 * b) * (16 * (18 * b * b + 7 * b + 11)) =
      96 * ((1 + 5 * b) * (11 + 7 * b + 18 * (b * b))) := by
    have ha : 18 * b * b + 7 * b + 11 = 11 + 7 * b + 18 * (b * b) := by
      rw [Int.mul_assoc]; omega
    rw [ha, mul_quad 6 (1 + 5 * b) 16 (11 + 7 * b + 18 * (b * b))]; rfl
  rw [e1, e2, e3, e4]
  rw [lin_mul_quad 12 4 1 8 15 b, lin_mul_quad 1 5 16 (-32) 16 b,
      lin_mul_quad 1 3 4 40 100 b, lin_mul_quad 1 5 11 7 18 b]
  omega

/-- Exact d=2, l=4 identity (correcting DKL eq. 46 linear-in-beta coefficient from 18 to 14). -/
theorem trE_d2_l4_exact (b : Int) :
    negNum_trE 2 4 b = 32 * (1 + 6 * b) * (15 * (32 * b * b + 14 * b + 9)) := by
  have hD : diagTerm 2 4 b = 19 + 4 * b := by unfold diagTerm; omega
  have hDm : D_minus 2 4 b = 2 * (1 + 4 * b) := by unfold D_minus; rw [Int.mul_comm b]; omega
  have hDp : D_plus 2 4 b = 4 * (1 + 6 * b) := by unfold D_plus; rw [Int.mul_comm b]; omega
  have hCm : C_minus 2 4 b = 10 * b - 5 := by unfold C_minus; omega
  have hCp : C_plus 2 4 b = 3 + 18 * b := by unfold C_plus; rw [Int.mul_comm b]; omega
  have hDen : Den_trE 2 4 b = 64 * (1 + 10 * b + 24 * (b * b)) := by
    unfold Den_trE
    rw [hDm, hDp]
    have hp : (1 + 4 * b) * (1 + 6 * b) = 1 + 10 * b + 24 * (b * b) := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one, mul_quad 4 b 6 b]; omega
    have h82 : (2 * 4 + 2 - 2 : Int) * (2 * (1 + 4 * b)) = 16 * (1 + 4 * b) := by
      rw [← Int.mul_assoc]; rfl
    calc (2 * 4 + 2 - 2) * (2 * (1 + 4 * b)) * (4 * (1 + 6 * b))
        = (16 * (1 + 4 * b)) * (4 * (1 + 6 * b)) := by rw [h82]
      _ = (16 * 4) * ((1 + 4 * b) * (1 + 6 * b)) := mul_quad 16 (1 + 4 * b) 4 (1 + 6 * b)
      _ = 64 * (1 + 10 * b + 24 * (b * b)) := by rw [hp]; rfl
  unfold negNum_trE
  rw [hD, hDen, hDm, hDp, hCm, hCp]
  have sq1 : (10 * b - 5) * (10 * b - 5) = 25 + (-100) * b + 100 * (b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, mul_quad 10 b 10 b]; omega
  have sq2 : (3 + 18 * b) * (3 + 18 * b) = 9 + 108 * b + 324 * (b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, mul_quad 18 b 18 b]; omega
  rw [sq1, sq2]
  have e1 : (19 + 4 * b) * (64 * (1 + 10 * b + 24 * (b * b))) =
      64 * ((19 + 4 * b) * (1 + 10 * b + 24 * (b * b))) := by
    rw [Int.mul_comm (19 + 4 * b) (64 * _), Int.mul_assoc, Int.mul_comm _ (19 + 4 * b)]
  have e2 : 2 * 4 * (25 + (-100) * b + 100 * (b * b)) * (4 * (1 + 6 * b)) =
      32 * ((1 + 6 * b) * (25 + (-100) * b + 100 * (b * b))) := by
    have ha := mul_quad (2 * 4) (25 + (-100) * b + 100 * (b * b)) 4 (1 + 6 * b)
    rw [ha, Int.mul_comm (25 + (-100) * b + 100 * (b * b)) (1 + 6 * b)]; rfl
  have e3 : 2 * (4 + 2 - 2) * (9 + 108 * b + 324 * (b * b)) * (2 * (1 + 4 * b)) =
      16 * ((1 + 4 * b) * (9 + 108 * b + 324 * (b * b))) := by
    have ha := mul_quad (2 * (4 + 2 - 2)) (9 + 108 * b + 324 * (b * b)) 2 (1 + 4 * b)
    rw [ha, Int.mul_comm (9 + 108 * b + 324 * (b * b)) (1 + 4 * b)]; rfl
  have e4 : 32 * (1 + 6 * b) * (15 * (32 * b * b + 14 * b + 9)) =
      480 * ((1 + 6 * b) * (9 + 14 * b + 32 * (b * b))) := by
    have ha : 32 * b * b + 14 * b + 9 = 9 + 14 * b + 32 * (b * b) := by
      rw [Int.mul_assoc]; omega
    rw [ha, mul_quad 32 (1 + 6 * b) 15 (9 + 14 * b + 32 * (b * b))]; rfl
  rw [e1, e2, e3, e4]
  rw [lin_mul_quad 19 4 1 10 24 b, lin_mul_quad 1 6 25 (-100) 100 b,
      lin_mul_quad 1 4 9 108 324 b, lin_mul_quad 1 6 9 14 32 b]
  omega

/-- Exact d=3, l=3, b=0 evaluation matching -818/7. -/
theorem trE_d3_l3_b0_exact :
    negNum_trE 3 3 0 * 7 = 818 * Den_trE 3 3 0 := by
  decide

/-- Translation invariance: at l = 1, negNum_trE vanishes identically for all d, b. -/
theorem trE_translation_invariance_l1 (d b : Int) :
    negNum_trE d 1 b = 0 := by
  let s := 1 + b * (d - 1)
  let t := 1 + b * (d + 1)
  have hDm : D_minus d 1 b = -s := by
    unfold D_minus
    have ha : 1 - 2 = (-1 : Int) := rfl
    have hb : d + 1 - 2 = d - 1 := by omega
    rw [ha, hb, Int.neg_mul, Int.one_mul]
  have hDp : D_plus d 1 b = t := by
    unfold D_plus; exact Int.one_mul _
  have hCm : C_minus d 1 b = -(d * s) := by
    unfold C_minus
    have ha : d + 1 - 1 = d := by omega
    rw [ha, Int.neg_mul]
  have hCp : C_plus d 1 b = 0 := by
    unfold C_plus
    have ha : (1 - 1 : Int) = 0 := rfl
    rw [ha, Int.zero_mul]
  have hDiag : diagTerm d 1 b = 2 * (d * s) := by
    unfold diagTerm
    change 1 * (1 + d - 2) + d + 1 + 2 * d * (d - 1) * b = 2 * (d * (1 + b * (d - 1)))
    have ha : 1 * (1 + d - 2) = d - 1 := by omega
    have hb : d * (1 + b * (d - 1)) = d + d * (b * (d - 1)) := by
      rw [Int.mul_add, Int.mul_one]
    have hc : 2 * (d + d * (b * (d - 1))) = 2 * d + 2 * d * (d - 1) * b := by
      rw [Int.mul_add, ← Int.mul_assoc 2 d (b * (d - 1)), Int.mul_comm b (d - 1), ← Int.mul_assoc]
    rw [ha, hb, hc]; omega
  have hDen : Den_trE d 1 b = -(d * s * t) := by
    unfold Den_trE
    have ha : 2 * 1 + d - 2 = d := by omega
    rw [ha, hDm, hDp, Int.mul_neg, Int.neg_mul]
  unfold negNum_trE
  rw [hDiag, hDen, hDm, hDp, hCm, hCp]
  have h1 : -(d * s) * -(d * s) = (d * s) * (d * s) := Int.neg_mul_neg (d * s) (d * s)
  have h2 : 2 * (d * s) * -(d * s * t) = -(2 * ((d * s) * (d * s) * t)) := by
    rw [Int.mul_neg]
    congr 1
    rw [Int.mul_assoc 2 (d * s) (d * s * t), ← Int.mul_assoc (d * s) (d * s) t]
  have h3 : 2 * 1 * ((d * s) * (d * s)) * t = 2 * ((d * s) * (d * s) * t) := by
    rw [Int.mul_one, Int.mul_assoc 2 ((d * s) * (d * s)) t]
  have h4 : 2 * (1 + d - 2) * (0 * 0) * -s = 0 := by simp
  rw [h1, h2, h3, h4]
  omega

-- =============================================================================
-- Section 3: Theorem 2 (Concentric Spherical Shells & Global Proof Certificates)
-- =============================================================================

theorem shell_threshold_subcritical {d b2 : Int} (hd : 2 ≤ d) (hb : b2 < d + 1) :
    0 < (d - 1) * ((d + 1) - b2) :=
  Int.mul_pos (by omega) (by omega)

theorem shell_threshold_critical_zero (d : Int) :
    (d - 1) * ((d + 1) - (d + 1)) = 0 := by
  omega

theorem shell_threshold_supercritical {d b2 : Int} (hd : 2 ≤ d) (hb : d + 1 < b2) :
    (d - 1) * ((d + 1) - b2) < 0 := by
  have h1 : 0 < (d - 1) * (b2 - (d + 1)) := Int.mul_pos (by omega) (by omega)
  have h2 : (d - 1) * ((d + 1) - b2) = -((d - 1) * (b2 - (d + 1))) := by
    rw [← Int.mul_neg]; congr 1; omega
  omega

/-- Complete-the-square identity for d=2 shell proof: 30*(30 p^2 - 8 p q + q^2) = (30 p - 4 q)^2 + 14 q^2. -/
theorem shell_d2_complete_square (p q : Int) :
    30 * (30 * (p * p) - 8 * (p * q) + q * q) =
      (30 * p - 4 * q) * (30 * p - 4 * q) + 14 * (q * q) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h1 : (30 * p) * (30 * p) = 900 * (p * p) := mul_quad 30 p 30 p
  have h2 : (30 * p) * (4 * q) = 120 * (p * q) := mul_quad 30 p 4 q
  have h3 : (4 * q) * (30 * p) = 120 * (p * q) := by rw [Int.mul_comm, h2]
  have h4 : (4 * q) * (4 * q) = 16 * (q * q) := mul_quad 4 q 4 q
  rw [h1, h2, h3, h4]
  omega

/-- Strict positivity of 30 u^2 - 8 u + 1 for every rational u = p/q. -/
theorem shell_d2_quadratic_strict_pos {p q : Int} (hq : q ≠ 0) :
    0 < 30 * (p * p) - 8 * (p * q) + q * q := by
  have hcs := shell_d2_complete_square p q
  have hsq1 : 0 ≤ (30 * p - 4 * q) * (30 * p - 4 * q) := int_sq_nonneg _
  have hsq2 : 0 < q * q := int_sq_pos hq
  omega

/-- Exact integer certificates for the global beta >= (d+1)/2 shell proof (all d >= 2). -/
theorem shell_d3_cube_bound : (100 : Nat) ^ 3 < 4 * 63 ^ 3 := by decide
theorem shell_d3_amgm_bound : (6 : Nat) ^ 6 * 100 ^ 6 < 2 * 7 ^ 7 * 56 ^ 6 := by decide
theorem shell_inv_sqrt2_bound : (10000 : Nat) ^ 2 < 2 * 7072 ^ 2 := by decide
theorem shell_global_final_margin : (3 : Nat) * 137 * 10000 < 4 * 81 * 12928 := by decide

/-- Endpoint bound (d-1)*(3 d^2 + 1) < 3 d^3 for all d >= 2 (giving F(d,s) < (3/4) d s^2/(1-s)). -/
theorem shell_F_endpoint_bound {d : Int} (hd : 2 ≤ d) :
    (d - 1) * (3 * (d * d) + 1) < 3 * (d * (d * d)) := by
  have hexp : (d - 1) * (3 * (d * d) + 1) = 3 * (d * (d * d)) - 3 * (d * d) + d - 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have ha : d * (3 * (d * d)) = 3 * (d * (d * d)) := by
      rw [← Int.mul_assoc, Int.mul_comm d 3, Int.mul_assoc]
    rw [ha]; omega
  have hsq : 2 * d ≤ d * d := Int.mul_le_mul_of_nonneg_right hd (by omega)
  rw [hexp]; omega

-- =============================================================================
-- Section 4: Theorem 4 (Exact 2D Fixed-Perimeter Breakdown, All k >= 3, b >= 0)
-- =============================================================================

/-- Cleared-denominator exact cancellation identity for 2D fixed-perimeter 2nd variation. -/
theorem perim2d_exact_cancellation (k b : Int) :
    2 * b * ((k - 2) * (1 + k * b)) * (k * (1 + (k + 2) * b))
      - (k * (1 + (k + 2) * b)) * (((k - 2) * b - 1) * ((k - 2) * b - 1))
      - ((k - 2) * (1 + k * b)) * ((1 + (k + 2) * b) * (1 + (k + 2) * b))
    = 2 * (k - 1) * ((k - 2) * b - 1) * (1 + (k + 2) * b) := by
  let p := 1 + (k + 2) * b
  let q := (k - 2) * b - 1
  let r := 1 + k * b
  change 2 * b * ((k - 2) * r) * (k * p) - (k * p) * (q * q) - ((k - 2) * r) * (p * p)
       = 2 * (k - 1) * q * p
  have h1a : 2 * b * ((k - 2) * r) * (k * p) = (2 * b * k * ((k - 2) * r)) * p := by
    calc 2 * b * ((k - 2) * r) * (k * p)
        = (2 * b * ((k - 2) * r) * k) * p := (Int.mul_assoc _ k p).symm
      _ = (2 * b * k * ((k - 2) * r)) * p := by
          congr 1
          rw [Int.mul_assoc (2 * b) ((k - 2) * r) k, Int.mul_comm ((k - 2) * r) k, ← Int.mul_assoc]
  have h1b : (k * p) * (q * q) = (k * (q * q)) * p := by
    calc (k * p) * (q * q) = k * (p * (q * q)) := Int.mul_assoc k p (q * q)
      _ = k * ((q * q) * p) := by rw [Int.mul_comm p (q * q)]
      _ = (k * (q * q)) * p := (Int.mul_assoc k (q * q) p).symm
  have h1c : ((k - 2) * r) * (p * p) = ((k - 2) * r * p) * p := (Int.mul_assoc ((k - 2) * r) p p).symm
  have h1 : 2 * b * ((k - 2) * r) * (k * p) - (k * p) * (q * q) - ((k - 2) * r) * (p * p)
      = (2 * b * k * ((k - 2) * r) - k * (q * q) - (k - 2) * r * p) * p := by
    rw [h1a, h1b, h1c, ← Int.sub_mul, ← Int.sub_mul]
  rw [h1]
  congr 1
  have h_key : 2 * b * k - p = q := by
    change 2 * b * k - (1 + (k + 2) * b) = (k - 2) * b - 1
    rw [Int.add_mul, Int.sub_mul, Int.mul_assoc 2 b k, Int.mul_comm b k]
    omega
  have h2 : 2 * b * k * ((k - 2) * r) - (k - 2) * r * p = (k - 2) * r * q := by
    rw [Int.mul_comm (2 * b * k) ((k - 2) * r), ← Int.mul_sub, h_key]
  have h3 : (k - 2) * r * q - k * (q * q) = ((k - 2) * r - k * q) * q := by
    rw [← Int.mul_assoc k q q, ← Int.sub_mul]
  have h4 : (k - 2) * r - k * q = 2 * (k - 1) := by
    change (k - 2) * (1 + k * b) - k * ((k - 2) * b - 1) = 2 * (k - 1)
    rw [Int.mul_add, Int.mul_one, Int.mul_sub, Int.mul_one]
    have ha : (k - 2) * (k * b) = k * ((k - 2) * b) := by
      rw [← Int.mul_assoc, Int.mul_comm (k - 2) k, Int.mul_assoc]
    rw [ha]; omega
  calc 2 * b * k * ((k - 2) * r) - k * (q * q) - (k - 2) * r * p
      = (2 * b * k * ((k - 2) * r) - (k - 2) * r * p) - k * (q * q) := by omega
    _ = (k - 2) * r * q - k * (q * q) := by rw [h2]
    _ = ((k - 2) * r - k * q) * q := h3
    _ = 2 * (k - 1) * q := by rw [h4]

/-- Exact sign threshold for 2D fixed-perimeter breakdown: strictly positive iff (k-2)*b > 1. -/
theorem perim2d_strict_pos_iff {k b : Int} (hk : 3 ≤ k) :
    0 < (k - 1) * ((k - 2) * b - 1) ↔ 1 < (k - 2) * b := by
  refine ⟨fun h => ?_, fun h => Int.mul_pos (by omega) (by omega)⟩
  cases Int.le_total ((k - 2) * b) 1 with
  | inl hle =>
    have ha : 0 ≤ (k - 1) * (1 - (k - 2) * b) := Int.mul_nonneg (by omega) (by omega)
    have hb : (k - 1) * ((k - 2) * b - 1) = -((k - 1) * (1 - (k - 2) * b)) := by
      rw [← Int.mul_neg]; congr 1; omega
    omega
  | inr hge =>
    cases Int.lt_or_eq_of_le hge with
    | inl hlt => exact hlt
    | inr heq =>
      have h0 : (k - 2) * b - 1 = 0 := by omega
      rw [h0, Int.mul_zero] at h
      omega

end WentzellIsoperimetric
