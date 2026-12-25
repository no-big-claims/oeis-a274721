import TwoBand.Height.LocalLayers
import TwoBand.Volume.Chebotarev
import TwoBand.A274721.DirectEndgame
import OAI.NumberTheory.Beal.Jets.FontaineBase
import OAI.NumberTheory.Beal.Jets.FontaineDual
import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# OEIS A274721 · Explicit Algebraic Setup, Local Derivative Bounds, Stability, and Contradiction

Formalizes Sections 3–5 of `oeis-a274721-direct.tex` and `a274721-audit/application.md`:
1. The explicit Galois number field `E0 k = ℚ(i, ζ₃, √M, U)` (`M = k² + 1`, `U³ = i(k + √M)`),
   its integrality and algebraic identities, and `TwoBand.Volume.IsRationalGroup (E0 k ≃ₐ[ℚ] E0 k)`.
2. The determinant-1 hexagonal Hermitian metric `hexMat`, the mark `markP k = (1 - U, ζ - ζ² U)`,
   and the exact global height bound `hHex (markP k) < (1 / 12) * log M + 2`.
3. The six primitive rational flags `flagSix`, exact local contacts at `p ∣ M` (`p > 3`),
   equal degree weight `1/2` of the two `ℚ(i)`-classes, and half-mass stability (`7/32 < 7/16`).
4. Explicit error bounds (`22 H < 25 T`, `T > 12000`, `C_p^0` sum, archimedean `2(C_P + D_P) < 18`)
   and local Fontaine derivative bounds `placeD_le_val_D` at all primes (`p = 2, 3, 17, p ∣ M, p ∤ 6M`).
5. Integrated lower bounds and final numerical contradiction (`real_spectral_bound_of_ineq`,
   `contradiction_of_spectral_ineq`, `contradiction_of_general_spectral_ineq`).
-/

noncomputable section
set_option autoImplicit false

namespace TwoBand.A274721

open scoped BigOperators Classical Matrix Polynomial Real
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Jets
open TwoBand.Height TwoBand.Volume

/-! ## Section 1 · Explicit Number Field `E₀` and Rational Galois Group -/

/-- The quadratic value `M(k) = k² + 1`. -/
def M_val (k : ℕ) : ℕ := k ^ 2 + 1

lemma M_val_pos (k : ℕ) : 0 < M_val k := Nat.succ_pos _

lemma M_val_ne_zero (k : ℕ) : M_val k ≠ 0 := (M_val_pos k).ne'

/-- Explicit primitive cube root of unity `ζ = (-1 + i√3) / 2` in `ℂ`. -/
def zetaC : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma zetaC_sq_add : zetaC ^ 2 + zetaC + 1 = 0 := by
  apply Complex.ext
  · simp [zetaC, sq]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  · simp [zetaC, sq]; ring

lemma zetaC_cube : zetaC ^ 3 = 1 := by
  have h := zetaC_sq_add
  linear_combination (zetaC - 1) * h

lemma zetaC_ne_one : zetaC ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  norm_num [zetaC] at hre

lemma star_zetaC : starRingEnd ℂ zetaC = zetaC ^ 2 := by
  apply Complex.ext
  · simp [zetaC, sq]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  · simp [zetaC, sq]; ring

/-- Explicit sixth-root-of-`i` phase `e^{iπ/6} = (√3 + i) / 2` in `ℂ`. -/
def ePi6C : ℂ := ⟨Real.sqrt 3 / 2, 1 / 2⟩

lemma ePi6C_cube : ePi6C ^ 3 = Complex.I := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext
  · simp [ePi6C, pow_succ]; linear_combination (Real.sqrt 3 / 8) * hsq
  · simp [ePi6C, pow_succ]; linear_combination (3 / 8 : ℝ) * hsq

lemma star_ePi6C : starRingEnd ℂ ePi6C = -zetaC * ePi6C := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext
  · simp [ePi6C, zetaC]; nlinarith
  · simp [ePi6C, zetaC]; nlinarith

lemma norm_ePi6C : ‖ePi6C‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [ePi6C]
  have h : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) + 1 / 2 * (1 / 2) = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [h, Real.sqrt_one]

/-- Real square root `√(k² + 1)` embedded in `ℂ`. -/
def sqrtMC (k : ℕ) : ℂ := ((Real.sqrt (M_val k : ℝ) : ℝ) : ℂ)

lemma sqrtMC_sq (k : ℕ) : sqrtMC k ^ 2 = (M_val k : ℂ) := by
  unfold sqrtMC
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (M_val k : ℝ))]
  norm_cast

lemma star_sqrtMC (k : ℕ) : starRingEnd ℂ (sqrtMC k) = sqrtMC k := by
  simp [sqrtMC]

/-- The real fundamental unit `δ = k + √(k² + 1) > 1`. -/
def deltaR (k : ℕ) : ℝ := (k : ℝ) + Real.sqrt (M_val k : ℝ)

lemma deltaR_pos (k : ℕ) : 0 < deltaR k := by
  unfold deltaR
  have h1 : (0 : ℝ) < Real.sqrt (M_val k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast M_val_pos k)
  linarith [Nat.cast_nonneg (α := ℝ) k]

lemma deltaR_mul_conj (k : ℕ) : deltaR k * (Real.sqrt (M_val k : ℝ) - (k : ℝ)) = 1 := by
  unfold deltaR M_val
  have hsq : Real.sqrt ((k ^ 2 + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 + 1 := by
    rw [Real.sq_sqrt (by positivity)]
    push_cast; ring
  nlinarith

lemma one_lt_deltaR {k : ℕ} (hk : 1 ≤ k) : 1 < deltaR k := by
  unfold deltaR
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (0 : ℝ) < Real.sqrt (M_val k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast M_val_pos k)
  linarith

lemma deltaR_lt_two_sqrtM (k : ℕ) : deltaR k < 2 * Real.sqrt (M_val k : ℝ) := by
  unfold deltaR M_val
  have hlt : (k : ℝ) < Real.sqrt ((k ^ 2 + 1 : ℕ) : ℝ) := by
    rw [Real.lt_sqrt (Nat.cast_nonneg k)]
    push_cast; linarith
  linarith

/-- Explicit complex generator `U = e^{iπ/6} δ^{1/3}` satisfying `U³ = i(k + √M)`. -/
def UC (k : ℕ) : ℂ := ePi6C * ((deltaR k ^ (1 / 3 : ℝ) : ℝ) : ℂ)

lemma UC_cube (k : ℕ) : UC k ^ 3 = Complex.I * ((k : ℂ) + sqrtMC k) := by
  unfold UC
  rw [mul_pow, ePi6C_cube, ← Complex.ofReal_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (deltaR_pos k).le]
  norm_num
  unfold deltaR sqrtMC
  push_cast
  rfl

lemma star_UC (k : ℕ) : starRingEnd ℂ (UC k) = -zetaC * UC k := by
  unfold UC
  rw [map_mul, star_ePi6C, Complex.conj_ofReal]
  ring

lemma norm_UC (k : ℕ) : ‖UC k‖ = deltaR k ^ (1 / 3 : ℝ) := by
  unfold UC
  rw [norm_mul, norm_ePi6C, one_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg (deltaR_pos k).le _)]

/-- The explicit intermediate field `E₀(k) = ℚ(i, ζ₃, √M, U) ⊆ ℂ`. -/
def E0Subfield (k : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({Complex.I, zetaC, sqrtMC k, UC k} : Set ℂ)

/-- The explicit number field `E₀(k)` as a `Type` (universe 0). -/
abbrev E0 (k : ℕ) : Type := ↥(E0Subfield k)

/-- The four explicit generators `i₀, ζ₀, sM₀, U₀` in `E0 k`. -/
def i0 (k : ℕ) : E0 k := ⟨Complex.I, IntermediateField.subset_adjoin _ _ (by simp)⟩
def zeta0 (k : ℕ) : E0 k := ⟨zetaC, IntermediateField.subset_adjoin _ _ (by simp)⟩
def sM0 (k : ℕ) : E0 k := ⟨sqrtMC k, IntermediateField.subset_adjoin _ _ (by simp)⟩
def U0 (k : ℕ) : E0 k := ⟨UC k, IntermediateField.subset_adjoin _ _ (by simp)⟩

/-- The unit `δ₀ = k + √M` in `E0 k`. -/
def delta0 (k : ℕ) : E0 k := (k : E0 k) + sM0 k

@[simp] lemma coe_i0 (k : ℕ) : ((i0 k : E0 k) : ℂ) = Complex.I := rfl
@[simp] lemma coe_zeta0 (k : ℕ) : ((zeta0 k : E0 k) : ℂ) = zetaC := rfl
@[simp] lemma coe_sM0 (k : ℕ) : ((sM0 k : E0 k) : ℂ) = sqrtMC k := rfl
@[simp] lemma coe_U0 (k : ℕ) : ((U0 k : E0 k) : ℂ) = UC k := rfl
@[simp] lemma coe_delta0 (k : ℕ) : ((delta0 k : E0 k) : ℂ) = (k : ℂ) + sqrtMC k := rfl

lemma i0_sq (k : ℕ) : i0 k ^ 2 = -1 := Subtype.ext (by simp [Complex.I_sq])

lemma i0_ne_zero (k : ℕ) : i0 k ≠ 0 := by
  intro h; have := i0_sq k; rw [h] at this; norm_num at this

lemma zeta0_sq_add (k : ℕ) : zeta0 k ^ 2 + zeta0 k + 1 = 0 :=
  Subtype.ext (by simpa using zetaC_sq_add)

lemma zeta0_cube (k : ℕ) : zeta0 k ^ 3 = 1 :=
  Subtype.ext (by simpa using zetaC_cube)

lemma zeta0_ne_one (k : ℕ) : zeta0 k ≠ 1 := fun h => zetaC_ne_one (congrArg Subtype.val h)

lemma zeta0_ne_zero (k : ℕ) : zeta0 k ≠ 0 := by
  intro h; have := zeta0_cube k; rw [h] at this; norm_num at this

lemma sM0_sq (k : ℕ) : sM0 k ^ 2 = (M_val k : E0 k) :=
  Subtype.ext (by simpa using sqrtMC_sq k)

lemma sM0_ne_zero (k : ℕ) : sM0 k ≠ 0 := by
  intro h
  have h1 := sM0_sq k
  rw [h, zero_pow two_ne_zero] at h1
  have h2 : (M_val k : E0 k) ≠ 0 := Nat.cast_ne_zero.mpr (M_val_ne_zero k)
  exact h2 h1.symm

lemma delta0_mul_conj (k : ℕ) : delta0 k * (sM0 k - (k : E0 k)) = 1 := by
  unfold delta0
  have hsq := sM0_sq k
  unfold M_val at hsq
  push_cast at hsq
  linear_combination hsq

lemma delta0_ne_zero (k : ℕ) : delta0 k ≠ 0 := by
  intro h; have := delta0_mul_conj k; rw [h, zero_mul] at this; exact zero_ne_one this

lemma U0_cube (k : ℕ) : U0 k ^ 3 = i0 k * delta0 k :=
  Subtype.ext (by simpa using UC_cube k)

lemma U0_ne_zero (k : ℕ) : U0 k ≠ 0 := by
  intro h
  have h1 := U0_cube k
  rw [h, zero_pow (by decide : 3 ≠ 0)] at h1
  exact mul_ne_zero (i0_ne_zero k) (delta0_ne_zero k) h1.symm

lemma U0_inv_cube (k : ℕ) : (U0 k)⁻¹ ^ 3 = i0 k * ((k : E0 k) - sM0 k) := by
  have hmul : (U0 k ^ 3) * (i0 k * ((k : E0 k) - sM0 k)) = 1 := by
    rw [U0_cube]
    linear_combination delta0 k * ((k : E0 k) - sM0 k) * i0_sq k + delta0_mul_conj k
  rw [inv_pow]
  exact inv_eq_of_mul_eq_one_right hmul

/-- Key identity `U⁶ - 1 = -2 √M δ` (`oeis-a274721-direct.tex` line 156). -/
lemma U0_six_sub_one (k : ℕ) : U0 k ^ 6 - 1 = -2 * sM0 k * delta0 k := by
  have h6 : U0 k ^ 6 = -(delta0 k ^ 2) := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, U0_cube, mul_pow, i0_sq]
    ring
  have hd : delta0 k ^ 2 + 1 = 2 * sM0 k * delta0 k := by
    have h1 := delta0_mul_conj k
    unfold delta0 at h1 ⊢
    linear_combination -h1
  linear_combination h6 - hd

/-- Relative polynomial `U⁶ - 2 i k U³ + 1 = 0` (`oeis-a274721-direct.tex` line 179). -/
lemma U0_poly_i (k : ℕ) : U0 k ^ 6 - 2 * i0 k * (k : E0 k) * U0 k ^ 3 + 1 = 0 := by
  have hsub : U0 k ^ 3 - i0 k * (k : E0 k) = i0 k * sM0 k := by
    rw [U0_cube, delta0]; ring
  have hsq : (U0 k ^ 3 - i0 k * (k : E0 k)) ^ 2 = (i0 k * sM0 k) ^ 2 := congrArg (· ^ 2) hsub
  have hm : sM0 k ^ 2 = (k : E0 k) ^ 2 + 1 := by
    have := sM0_sq k; unfold M_val at this; push_cast at this; exact this
  have hi := i0_sq k
  linear_combination hsq + (sM0 k ^ 2 - (k : E0 k) ^ 2) * hi - hm

/-- Monic rational degree-12 polynomial `(U⁶ + 1)² + 4 k² U⁶ = 0` satisfied by `U₀`. -/
lemma U0_poly_rat (k : ℕ) : (U0 k ^ 6 + 1) ^ 2 + 4 * (k : E0 k) ^ 2 * U0 k ^ 6 = 0 := by
  have h1 : U0 k ^ 6 + 1 = 2 * i0 k * (k : E0 k) * U0 k ^ 3 := by
    linear_combination U0_poly_i k
  have hsq := congrArg (· ^ 2) h1
  linear_combination hsq + 4 * (k : E0 k) ^ 2 * U0 k ^ 6 * i0_sq k

/-! ### Integrality over `ℤ` -/

lemma isIntegral_i0 (k : ℕ) : IsIntegral ℤ (i0 k) :=
  ⟨Polynomial.X ^ 2 + 1, by monicity!, by simp [i0_sq]⟩

lemma isIntegral_zeta0 (k : ℕ) : IsIntegral ℤ (zeta0 k) :=
  ⟨Polynomial.X ^ 2 + Polynomial.X + 1, by monicity!, by simp [zeta0_sq_add]⟩

lemma isIntegral_sM0 (k : ℕ) : IsIntegral ℤ (sM0 k) :=
  ⟨Polynomial.X ^ 2 - Polynomial.C (M_val k : ℤ), by monicity!, by simp [sM0_sq]⟩

lemma isIntegral_delta0 (k : ℕ) : IsIntegral ℤ (delta0 k) :=
  (isIntegral_natCast (R := ℤ) k).add (isIntegral_sM0 k)

lemma isIntegral_delta0_inv (k : ℕ) : IsIntegral ℤ (delta0 k)⁻¹ := by
  have h : (delta0 k)⁻¹ = sM0 k - (k : E0 k) := inv_eq_of_mul_eq_one_right (delta0_mul_conj k)
  rw [h]
  exact (isIntegral_sM0 k).sub (isIntegral_natCast (R := ℤ) k)

private lemma monic_polyU_int (k : ℕ) :
    ((Polynomial.X ^ 6 + 1 : ℤ[X]) ^ 2 +
      Polynomial.C (4 * (k : ℤ) ^ 2) * Polynomial.X ^ 6).Monic := by
  have h1 : ((Polynomial.X ^ 6 + 1 : ℤ[X]) ^ 2).Monic :=
    (by monicity! : (Polynomial.X ^ 6 + 1 : ℤ[X]).Monic).pow 2
  have hdeg1 : ((Polynomial.X ^ 6 + 1 : ℤ[X]) ^ 2).natDegree = 12 := by
    rw [Polynomial.natDegree_pow, show (Polynomial.X ^ 6 + 1 : ℤ[X]).natDegree = 6 by compute_degree!]
  have hlt : (Polynomial.C (4 * (k : ℤ) ^ 2) * Polynomial.X ^ 6 : ℤ[X]).degree <
      ((Polynomial.X ^ 6 + 1 : ℤ[X]) ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree h1.ne_zero, hdeg1]
    calc (Polynomial.C (4 * (k : ℤ) ^ 2) * Polynomial.X ^ 6 : ℤ[X]).degree
        ≤ (Polynomial.C (4 * (k : ℤ) ^ 2) : ℤ[X]).degree + (Polynomial.X ^ 6 : ℤ[X]).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + 6 := add_le_add Polynomial.degree_C_le (by simp)
      _ < (12 : WithBot ℕ) := by decide
  exact h1.add_of_left hlt

lemma isIntegral_U0 (k : ℕ) : IsIntegral ℤ (U0 k) := by
  refine ⟨(Polynomial.X ^ 6 + 1) ^ 2 + Polynomial.C (4 * (k : ℤ) ^ 2) * Polynomial.X ^ 6,
    monic_polyU_int k, ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_C]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
  exact U0_poly_rat k

lemma isIntegral_U0_inv (k : ℕ) : IsIntegral ℤ (U0 k)⁻¹ := by
  have hrat : ((U0 k)⁻¹ ^ 6 + 1) ^ 2 + 4 * (k : E0 k) ^ 2 * (U0 k)⁻¹ ^ 6 = 0 := by
    have hne : U0 k ^ 12 ≠ 0 := pow_ne_zero 12 (U0_ne_zero k)
    apply mul_left_cancel₀ hne
    rw [mul_zero]
    have h : U0 k ^ 12 * (((U0 k)⁻¹ ^ 6 + 1) ^ 2 + 4 * (k : E0 k) ^ 2 * (U0 k)⁻¹ ^ 6) =
        (U0 k ^ 6 + 1) ^ 2 + 4 * (k : E0 k) ^ 2 * U0 k ^ 6 := by
      have hu : U0 k ≠ 0 := U0_ne_zero k
      field_simp [hu]
      ring
    rw [h, U0_poly_rat]
  refine ⟨(Polynomial.X ^ 6 + 1) ^ 2 + Polynomial.C (4 * (k : ℤ) ^ 2) * Polynomial.X ^ 6,
    monic_polyU_int k, ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, Polynomial.eval₂_C]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
  exact hrat

/-! ### Finite-Dimensionality, Splitting Field, `NumberField`, and `IsGalois` -/

/-- The rational polynomial whose splitting field is `E0 k`. -/
def definingPoly (k : ℕ) : ℚ[X] :=
  (Polynomial.X ^ 2 + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) *
    (Polynomial.X ^ 2 - Polynomial.C (M_val k : ℚ)) *
    ((Polynomial.X ^ 6 + 1) ^ 2 + Polynomial.C (4 * (k : ℚ) ^ 2) * Polynomial.X ^ 6)

lemma definingPoly_ne_zero (k : ℕ) : definingPoly k ≠ 0 := by
  unfold definingPoly
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this
  · intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this
  · intro h; have := congrArg (fun p => p.coeff 2) h; norm_num at this
  · intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this

private lemma isIntegral_rat_of_int {R : Type*} [CommRing R] [Algebra ℚ R] {x : R}
    (hx : IsIntegral ℤ x) : IsIntegral ℚ x :=
  IsIntegral.tower_top (R := ℤ) (A := ℚ) hx

instance instFiniteDimensionalE0 (k : ℕ) : FiniteDimensional ℚ (E0 k) := by
  unfold E0 E0Subfield
  have hfin : ({Complex.I, zetaC, sqrtMC k, UC k} : Set ℂ).Finite := by
    simp
  have : Finite ({Complex.I, zetaC, sqrtMC k, UC k} : Set ℂ) := hfin.to_subtype
  refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 2 + 1, by monicity!, by simp [Complex.I_sq]⟩
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 2 + Polynomial.X + 1, by monicity!, by simp [zetaC_sq_add]⟩
  · exact isIntegral_rat_of_int ⟨Polynomial.X ^ 2 - Polynomial.C (M_val k : ℤ), by monicity!, by simp [sqrtMC_sq]⟩
  · exact (isIntegral_rat_of_int (isIntegral_U0 k)).map (E0Subfield k).val

instance instNumberFieldE0 (k : ℕ) : NumberField (E0 k) where
  to_charZero := inferInstance
  to_finiteDimensional := instFiniteDimensionalE0 k

private lemma factor_cube_sub (k : ℕ) (a : E0 k) :
    Polynomial.X ^ 3 - Polynomial.C (a ^ 3) =
      (Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C (zeta0 k * a)) *
      (Polynomial.X - Polynomial.C (zeta0 k ^ 2 * a)) := by
  have hz1 := zeta0_sq_add k
  have hz3 := zeta0_cube k
  apply Polynomial.ext
  intro n
  have hcoef : (Polynomial.X ^ 3 - Polynomial.C (a ^ 3) : (E0 k)[X]) -
      (Polynomial.X - Polynomial.C a) *
      (Polynomial.X - Polynomial.C (zeta0 k * a)) *
      (Polynomial.X - Polynomial.C (zeta0 k ^ 2 * a)) = 0 := by
    calc (Polynomial.X ^ 3 - Polynomial.C (a ^ 3) : (E0 k)[X]) -
          (Polynomial.X - Polynomial.C a) *
          (Polynomial.X - Polynomial.C (zeta0 k * a)) *
          (Polynomial.X - Polynomial.C (zeta0 k ^ 2 * a))
        = Polynomial.C (a * (zeta0 k ^ 2 + zeta0 k + 1)) * Polynomial.X ^ 2 -
          Polynomial.C (a ^ 2 * zeta0 k * (zeta0 k ^ 2 + zeta0 k + 1)) * Polynomial.X +
          Polynomial.C (a ^ 3 * (zeta0 k ^ 3 - 1)) := by
            simp only [map_add, map_sub, map_mul, map_pow, map_one]
            ring
      _ = 0 := by rw [hz1, hz3]; simp
  exact sub_eq_zero.mp (congrArg (fun p : (E0 k)[X] => p.coeff n) hcoef)

private lemma splits_cube_sub (k : ℕ) (a : E0 k) :
    (Polynomial.X ^ 3 - Polynomial.C (a ^ 3) : (E0 k)[X]).Splits := by
  rw [factor_cube_sub k a]
  exact ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)).mul
    (Polynomial.Splits.X_sub_C _)

instance instIsSplittingFieldE0 (k : ℕ) :
    Polynomial.IsSplittingField ℚ (E0 k) (definingPoly k) := by
  refine Polynomial.IsSplittingField.mk ?_ ?_
  · -- Splits in `E0 k`
    unfold definingPoly
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_C, eq_ratCast, Rat.cast_natCast,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    refine Polynomial.Splits.mul (Polynomial.Splits.mul (Polynomial.Splits.mul ?_ ?_) ?_) ?_
    · have h1 : (Polynomial.X ^ 2 + 1 : (E0 k)[X]) =
          (Polynomial.X - Polynomial.C (i0 k)) * (Polynomial.X - Polynomial.C (-i0 k)) := by
        have hi := i0_sq k
        calc (Polynomial.X ^ 2 + 1 : (E0 k)[X])
            = Polynomial.X ^ 2 - Polynomial.C (i0 k ^ 2) := by rw [hi]; simp
          _ = (Polynomial.X - Polynomial.C (i0 k)) * (Polynomial.X - Polynomial.C (-i0 k)) := by
              simp only [map_neg, map_pow]; ring
      rw [h1]
      exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · have h2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : (E0 k)[X]) =
          (Polynomial.X - Polynomial.C (zeta0 k)) * (Polynomial.X - Polynomial.C (zeta0 k ^ 2)) := by
        have hz1 := zeta0_sq_add k
        have hz3 := zeta0_cube k
        have hsub : (Polynomial.X ^ 2 + Polynomial.X + 1 : (E0 k)[X]) -
            (Polynomial.X - Polynomial.C (zeta0 k)) * (Polynomial.X - Polynomial.C (zeta0 k ^ 2)) = 0 := by
          calc _ = Polynomial.C (zeta0 k ^ 2 + zeta0 k + 1) * Polynomial.X +
                  Polynomial.C (1 - zeta0 k ^ 3) := by
                    simp only [map_add, map_sub, map_pow, map_one]; ring
            _ = 0 := by rw [hz1, hz3]; simp
        exact sub_eq_zero.mp hsub
      rw [h2]
      exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · have h3 : (Polynomial.X ^ 2 - Polynomial.C (M_val k : E0 k) : (E0 k)[X]) =
          (Polynomial.X - Polynomial.C (sM0 k)) * (Polynomial.X - Polynomial.C (-sM0 k)) := by
        rw [← sM0_sq k]
        simp only [map_neg, map_pow]; ring
      rw [h3]
      exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · have h4 : ((Polynomial.X ^ 6 + 1) ^ 2 +
            Polynomial.C (4 * (k : E0 k) ^ 2) * Polynomial.X ^ 6 : (E0 k)[X]) =
          (Polynomial.X ^ 3 - Polynomial.C (U0 k ^ 3)) *
          (Polynomial.X ^ 3 - Polynomial.C ((U0 k)⁻¹ ^ 3)) *
          (Polynomial.X ^ 3 - Polynomial.C ((-U0 k) ^ 3)) *
          (Polynomial.X ^ 3 - Polynomial.C ((-(U0 k)⁻¹) ^ 3)) := by
        have hsum : U0 k ^ 3 + (U0 k)⁻¹ ^ 3 = 2 * i0 k * (k : E0 k) := by
          rw [U0_cube, U0_inv_cube, delta0]; ring
        have hprod : U0 k ^ 3 * (U0 k)⁻¹ ^ 3 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ (U0_ne_zero k), one_pow]
        have hi := i0_sq k
        have hneg1 : (-U0 k) ^ 3 = -(U0 k ^ 3) := by ring
        have hneg2 : (-(U0 k)⁻¹) ^ 3 = -((U0 k)⁻¹ ^ 3) := by ring
        rw [hneg1, hneg2]
        have hfac1 : (Polynomial.X ^ 3 - Polynomial.C (U0 k ^ 3)) *
            (Polynomial.X ^ 3 - Polynomial.C ((U0 k)⁻¹ ^ 3)) =
            Polynomial.X ^ 6 - Polynomial.C (2 * i0 k * (k : E0 k)) * Polynomial.X ^ 3 + 1 := by
          rw [← hsum]
          calc _ = Polynomial.X ^ 6 - Polynomial.C (U0 k ^ 3 + (U0 k)⁻¹ ^ 3) * Polynomial.X ^ 3 +
                  Polynomial.C (U0 k ^ 3 * (U0 k)⁻¹ ^ 3) := by
                    simp only [map_add, map_mul]; ring
            _ = _ := by rw [hprod, map_one]
        have hfac2 : (Polynomial.X ^ 3 - Polynomial.C (-(U0 k ^ 3))) *
            (Polynomial.X ^ 3 - Polynomial.C (-((U0 k)⁻¹ ^ 3))) =
            Polynomial.X ^ 6 + Polynomial.C (2 * i0 k * (k : E0 k)) * Polynomial.X ^ 3 + 1 := by
          rw [← hsum]
          calc _ = Polynomial.X ^ 6 + Polynomial.C (U0 k ^ 3 + (U0 k)⁻¹ ^ 3) * Polynomial.X ^ 3 +
                  Polynomial.C (U0 k ^ 3 * (U0 k)⁻¹ ^ 3) := by
                    simp only [map_add, map_neg, map_mul]; ring
            _ = _ := by rw [hprod, map_one]
        calc ((Polynomial.X ^ 6 + 1) ^ 2 +
                Polynomial.C (4 * (k : E0 k) ^ 2) * Polynomial.X ^ 6 : (E0 k)[X])
            = (Polynomial.X ^ 6 + 1) ^ 2 -
              (Polynomial.C (2 * i0 k * (k : E0 k)) * Polynomial.X ^ 3) ^ 2 := by
                have hsqc : (2 * i0 k * (k : E0 k)) ^ 2 = -(4 * (k : E0 k) ^ 2) := by
                  linear_combination 4 * (k : E0 k) ^ 2 * hi
                rw [mul_pow, ← map_pow, hsqc, map_neg, ← pow_mul]
                ring
          _ = (Polynomial.X ^ 6 - Polynomial.C (2 * i0 k * (k : E0 k)) * Polynomial.X ^ 3 + 1) *
              (Polynomial.X ^ 6 + Polynomial.C (2 * i0 k * (k : E0 k)) * Polynomial.X ^ 3 + 1) := by
                ring
          _ = ((Polynomial.X ^ 3 - Polynomial.C (U0 k ^ 3)) *
                (Polynomial.X ^ 3 - Polynomial.C ((U0 k)⁻¹ ^ 3))) *
              ((Polynomial.X ^ 3 - Polynomial.C (-(U0 k ^ 3))) *
                (Polynomial.X ^ 3 - Polynomial.C (-((U0 k)⁻¹ ^ 3)))) := by
                rw [hfac1, hfac2]
          _ = _ := by ring
      rw [h4]
      exact (((splits_cube_sub k (U0 k)).mul (splits_cube_sub k (U0 k)⁻¹)).mul
        (splits_cube_sub k (-U0 k))).mul (splits_cube_sub k (-(U0 k)⁻¹))
  · -- `Algebra.adjoin ℚ (rootSet (definingPoly k) (E0 k)) = ⊤`
    have hmap_ne : Polynomial.map (algebraMap ℚ (E0 k)) (definingPoly k) ≠ 0 :=
      Polynomial.map_ne_zero (definingPoly_ne_zero k)
    have hmem_root : ∀ x ∈ ({i0 k, zeta0 k, sM0 k, U0 k} : Set (E0 k)),
        x ∈ (definingPoly k).rootSet (E0 k) := by
      intro x hx
      rw [Polynomial.mem_rootSet_of_ne (definingPoly_ne_zero k)]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      unfold definingPoly
      simp only [map_mul, map_add, map_sub, map_pow, map_one, Polynomial.aeval_X,
        Polynomial.aeval_C, eq_ratCast, Rat.cast_natCast, Rat.cast_ofNat]
      rcases hx with rfl | rfl | rfl | rfl
      · rw [i0_sq]; ring
      · rw [zeta0_sq_add]; ring
      · rw [sM0_sq]; ring
      · rw [U0_poly_rat]; ring
    have hadj_top : IntermediateField.adjoin ℚ ({i0 k, zeta0 k, sM0 k, U0 k} : Set (E0 k)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : (x : ℂ) ∈ E0Subfield k := x.2
      unfold E0Subfield at hx
      let S : IntermediateField ℚ ℂ :=
        (IntermediateField.adjoin ℚ ({i0 k, zeta0 k, sM0 k, U0 k} : Set (E0 k))).map
          (E0Subfield k).val
      have hsub : E0Subfield k ≤ S := by
        unfold E0Subfield
        rw [IntermediateField.adjoin_le_iff]
        intro c hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact ⟨i0 k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨zeta0 k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨sM0 k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨U0 k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      obtain ⟨y, hy, hyx⟩ := hsub hx
      have : y = x := Subtype.ext hyx
      rwa [← this]
    have halg : ∀ x ∈ (definingPoly k).rootSet (E0 k), IsAlgebraic ℚ x := fun x _ =>
      Algebra.IsAlgebraic.isAlgebraic x
    apply Algebra.adjoin_eq_top_of_intermediateField halg
    rw [eq_top_iff, ← hadj_top]
    exact IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin _ _ (hmem_root x hx)

instance instNormalE0 (k : ℕ) : Normal ℚ (E0 k) :=
  Normal.of_isSplittingField (definingPoly k)

instance instIsGaloisE0 (k : ℕ) : IsGalois ℚ (E0 k) where

/-! ### Complex Conjugation Automorphism and Rational Galois Group -/

private lemma conj_mem_E0Subfield (k : ℕ) {z : ℂ} (hz : z ∈ E0Subfield k) :
    starRingEnd ℂ z ∈ E0Subfield k := by
  let S : IntermediateField ℚ ℂ := (E0Subfield k).comap
    { toRingHom := starRingEnd ℂ
      commutes' := fun q => by simp }
  have hle : E0Subfield k ≤ S := by
    unfold E0Subfield
    rw [IntermediateField.adjoin_le_iff]
    intro c hc
    change starRingEnd ℂ c ∈ E0Subfield k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · rw [Complex.conj_I]
      exact (E0Subfield k).neg_mem (i0 k).2
    · rw [star_zetaC]
      exact (E0Subfield k).pow_mem (zeta0 k).2 2
    · rw [star_sqrtMC]
      exact (sM0 k).2
    · rw [star_UC]
      exact (E0Subfield k).mul_mem ((E0Subfield k).neg_mem (zeta0 k).2) (U0 k).2
  exact hle hz

/-- Complex conjugation restricted to `E0 k` as a `ℚ`-algebra automorphism. -/
def conjAut (k : ℕ) : E0 k ≃ₐ[ℚ] E0 k where
  toFun x := ⟨starRingEnd ℂ x.1, conj_mem_E0Subfield k x.2⟩
  invFun x := ⟨starRingEnd ℂ x.1, conj_mem_E0Subfield k x.2⟩
  left_inv x := Subtype.ext (Complex.conj_conj x.1)
  right_inv x := Subtype.ext (Complex.conj_conj x.1)
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) x.1 y.1)
  commutes' q := Subtype.ext (by simp)

@[simp] lemma conjAut_i0 (k : ℕ) : conjAut k (i0 k) = -i0 k := Subtype.ext Complex.conj_I
@[simp] lemma conjAut_zeta0 (k : ℕ) : conjAut k (zeta0 k) = zeta0 k ^ 2 := Subtype.ext star_zetaC
@[simp] lemma conjAut_sM0 (k : ℕ) : conjAut k (sM0 k) = sM0 k := Subtype.ext (star_sqrtMC k)
@[simp] lemma conjAut_U0 (k : ℕ) : conjAut k (U0 k) = -zeta0 k * U0 k := Subtype.ext (star_UC k)

lemma conjAut_invol (k : ℕ) : conjAut k * conjAut k = 1 := by
  ext x
  exact Complex.conj_conj x.1

lemma conjAut_inv (k : ℕ) : (conjAut k)⁻¹ = conjAut k :=
  inv_eq_of_mul_eq_one_right (conjAut_invol k)

lemma algEquiv_ext_gens {k : ℕ} {g₁ g₂ : E0 k ≃ₐ[ℚ] E0 k}
    (hi : g₁ (i0 k) = g₂ (i0 k))
    (hζ : g₁ (zeta0 k) = g₂ (zeta0 k))
    (hsM : g₁ (sM0 k) = g₂ (sM0 k))
    (hU : g₁ (U0 k) = g₂ (U0 k)) : g₁ = g₂ := by
  have heq : (g₁.toAlgHom : E0 k →ₐ[ℚ] E0 k) = g₂.toAlgHom := by
    have htop : IntermediateField.adjoin ℚ ({i0 k, zeta0 k, sM0 k, U0 k} : Set (E0 k)) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      let S : IntermediateField ℚ ℂ :=
        (IntermediateField.adjoin ℚ ({i0 k, zeta0 k, sM0 k, U0 k} : Set (E0 k))).map
          (E0Subfield k).val
      have hsub : E0Subfield k ≤ S := by
        unfold E0Subfield
        rw [IntermediateField.adjoin_le_iff]
        intro c hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact ⟨i0 k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨zeta0 k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨sM0 k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
        · exact ⟨U0 k, IntermediateField.subset_adjoin _ _ (by simp), rfl⟩
      obtain ⟨y, hy, hyx⟩ := hsub x.2
      rwa [← Subtype.ext hyx]
    have halg : Algebra.adjoin ℚ ({i0 k, zeta0 k, sM0 k, U0 k} : Set (E0 k)) = ⊤ :=
      Algebra.adjoin_eq_top_of_intermediateField (fun x _ => Algebra.IsAlgebraic.isAlgebraic x) htop
    refine AlgHom.ext fun x => ?_
    have hx : x ∈ Algebra.adjoin ℚ ({i0 k, zeta0 k, sM0 k, U0 k} : Set (E0 k)) := by
      rw [halg]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    · intro q; simp
    · intro a b _ _ ha hb; simp only [map_add]; exact congrArg₂ (· + ·) ha hb
    · intro a b _ _ ha hb; simp only [map_mul]; exact congrArg₂ (· * ·) ha hb
  exact AlgEquiv.ext (AlgHom.congr_fun heq)

private lemma aut_i0_cases {k : ℕ} (g : E0 k ≃ₐ[ℚ] E0 k) :
    g (i0 k) = i0 k ∨ g (i0 k) = -i0 k := by
  have h : g (i0 k) ^ 2 = i0 k ^ 2 := by rw [← map_pow, i0_sq, map_neg, map_one]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

private lemma aut_zeta0_cases {k : ℕ} (g : E0 k ≃ₐ[ℚ] E0 k) :
    g (zeta0 k) = zeta0 k ∨ g (zeta0 k) = zeta0 k ^ 2 := by
  have h : (g (zeta0 k) - zeta0 k) * (g (zeta0 k) - zeta0 k ^ 2) = 0 := by
    have hg : g (zeta0 k) ^ 2 + g (zeta0 k) + 1 = 0 := by
      have := congrArg g (zeta0_sq_add k)
      simpa only [map_add, map_pow, map_one, map_zero] using this
    linear_combination hg - g (zeta0 k) * zeta0_sq_add k + zeta0_cube k
  rcases mul_eq_zero.mp h with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h2)

private lemma aut_sM0_cases {k : ℕ} (g : E0 k ≃ₐ[ℚ] E0 k) :
    g (sM0 k) = sM0 k ∨ g (sM0 k) = -sM0 k := by
  have h : g (sM0 k) ^ 2 = sM0 k ^ 2 := by rw [← map_pow, sM0_sq, map_natCast]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

private lemma cube_eq_one_cases {k : ℕ} {c : E0 k} (hc : c ^ 3 = 1) :
    c = 1 ∨ c = zeta0 k ∨ c = zeta0 k ^ 2 := by
  have hfac : (c - 1) * (c - zeta0 k) * (c - zeta0 k ^ 2) = 0 := by
    have hq : (c - zeta0 k) * (c - zeta0 k ^ 2) = c ^ 2 + c + 1 := by
      linear_combination -c * zeta0_sq_add k + zeta0_cube k
    rw [mul_assoc, hq]
    linear_combination hc
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

/-- The Galois group `Gal(E0 k / ℚ)` is a rational group (`TwoBand.Volume.IsRationalGroup`),
proved directly via `TwoBand.Volume.isRationalGroup_a274721`. -/
theorem isRationalGroup_E0 (k : ℕ) : TwoBand.Volume.IsRationalGroup (E0 k ≃ₐ[ℚ] E0 k) := by
  let Fbase : IntermediateField ℚ (E0 k) :=
    IntermediateField.adjoin ℚ ({i0 k, zeta0 k, sM0 k} : Set (E0 k))
  let N : Subgroup (E0 k ≃ₐ[ℚ] E0 k) := Fbase.fixingSubgroup
  have hmemN : ∀ h : E0 k ≃ₐ[ℚ] E0 k,
      h ∈ N ↔ h (i0 k) = i0 k ∧ h (zeta0 k) = zeta0 k ∧ h (sM0 k) = sM0 k := by
    intro h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hh
      exact ⟨hh _ (IntermediateField.subset_adjoin _ _ (by simp)),
             hh _ (IntermediateField.subset_adjoin _ _ (by simp)),
             hh _ (IntermediateField.subset_adjoin _ _ (by simp))⟩
    · rintro ⟨hi, hζ, hsM⟩ x hx
      have halg : Algebra.adjoin ℚ ({i0 k, zeta0 k, sM0 k} : Set (E0 k)) = Fbase.toSubalgebra :=
        (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun y _ =>
          Algebra.IsAlgebraic.isAlgebraic y).symm
      have hx' : x ∈ Algebra.adjoin ℚ ({i0 k, zeta0 k, sM0 k} : Set (E0 k)) := by
        rw [halg]; exact hx
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx'
      · intro y hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      · intro q; exact h.commutes q
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]
  have hN_normal : N.Normal := by
    refine ⟨fun h hh g => (hmemN _).mpr ?_⟩
    obtain ⟨hi, hζ, hsM⟩ := (hmemN h).mp hh
    have hact : ∀ x : E0 k, (g * h * g⁻¹) x = g (h (g⁻¹ x)) := fun _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hact]
      rcases aut_i0_cases g⁻¹ with h1 | h1
      · rw [h1, hi]
        have := congrArg g h1; simpa using this.symm
      · rw [h1, map_neg, hi, map_neg]
        have := congrArg g h1; simpa using this.symm
    · rw [hact]
      rcases aut_zeta0_cases g⁻¹ with h1 | h1
      · rw [h1, hζ]
        have := congrArg g h1; simpa using this.symm
      · rw [h1, map_pow, hζ]
        have := congrArg g h1; simpa using this.symm
    · rw [hact]
      rcases aut_sM0_cases g⁻¹ with h1 | h1
      · rw [h1, hsM]
        have := congrArg g h1; simpa using this.symm
      · rw [h1, map_neg, hsM, map_neg]
        have := congrArg g h1; simpa using this.symm
  have : N.Normal := hN_normal
  have hQ : ∀ g : E0 k ≃ₐ[ℚ] E0 k, g ^ 2 ∈ N := by
    intro g
    rw [hmemN]
    have hsq_act : ∀ x : E0 k, (g ^ 2) x = g (g x) := fun _ => rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hsq_act]
      rcases aut_i0_cases g with h1 | h1
      · rw [h1, h1]
      · rw [h1, map_neg, h1, neg_neg]
    · rw [hsq_act]
      rcases aut_zeta0_cases g with h1 | h1
      · rw [h1, h1]
      · rw [h1, map_pow, h1, ← pow_mul]
        calc zeta0 k ^ 4 = zeta0 k ^ 3 * zeta0 k := by ring
          _ = zeta0 k := by rw [zeta0_cube, one_mul]
    · rw [hsq_act]
      rcases aut_sM0_cases g with h1 | h1
      · rw [h1, h1]
      · rw [h1, map_neg, h1, neg_neg]
  have hN_action : ∀ h ∈ N, ∃ c : E0 k, c ^ 3 = 1 ∧ h (U0 k) = c * U0 k := by
    intro h hh
    obtain ⟨hi, hζ, hsM⟩ := (hmemN h).mp hh
    refine ⟨h (U0 k) / U0 k, ?_, div_mul_cancel₀ _ (U0_ne_zero k) |>.symm⟩
    rw [div_pow, ← map_pow, U0_cube, map_mul, hi, delta0, map_add, map_natCast, hsM, ← delta0,
      ← U0_cube, div_self (pow_ne_zero 3 (U0_ne_zero k))]
  -- Prove `Nat.card N ∣ 3` by an injective group hom `N →* Subgroup.zpowers (Units.mk0 (zeta0 k) _)`.
  have hN_card : Nat.card N ∣ 3 := by
    let uζ : (E0 k)ˣ := Units.mk0 (zeta0 k) (zeta0_ne_zero k)
    let C3 : Subgroup (E0 k)ˣ := Subgroup.zpowers uζ
    have huζ_ord : orderOf uζ = 3 := by
      apply orderOf_eq_prime (by ext; simp [uζ, zeta0_cube])
      intro h1
      exact zeta0_ne_one k (congrArg Units.val h1)
    have hC3_card : Nat.card C3 = 3 := by
      rw [Nat.card_zpowers, huζ_ord]
    let φ : N →* C3 :=
      { toFun := fun h =>
          let hdiv_ne : h.1 (U0 k) / U0 k ≠ 0 := div_ne_zero (by
            intro h0; exact U0_ne_zero k (h.1.injective (h0.trans (map_zero h.1).symm)))
            (U0_ne_zero k)
          ⟨Units.mk0 (h.1 (U0 k) / U0 k) hdiv_ne, by
            obtain ⟨c, hc3, hce⟩ := hN_action h.1 h.2
            have hval : h.1 (U0 k) / U0 k = c := by
              rw [hce, mul_div_cancel_right₀ _ (U0_ne_zero k)]
            rcases cube_eq_one_cases hc3 with rfl | rfl | rfl
            · have : Units.mk0 (h.1 (U0 k) / U0 k) hdiv_ne = (1 : (E0 k)ˣ) := Units.ext hval
              rw [this]; exact C3.one_mem
            · have : Units.mk0 (h.1 (U0 k) / U0 k) hdiv_ne = uζ := Units.ext hval
              rw [this]; exact Subgroup.mem_zpowers uζ
            · have : Units.mk0 (h.1 (U0 k) / U0 k) hdiv_ne = uζ ^ 2 := Units.ext (by simpa [uζ] using hval)
              rw [this]; exact C3.pow_mem (Subgroup.mem_zpowers uζ) 2⟩
        map_one' := by
          apply Subtype.ext; apply Units.ext; exact div_self (U0_ne_zero k)
        map_mul' := fun h₁ h₂ => by
          apply Subtype.ext; apply Units.ext
          obtain ⟨c₂, hc₂3, hce₂⟩ := hN_action h₂.1 h₂.2
          obtain ⟨_, hζ₁, _⟩ := (hmemN h₁.1).mp h₁.2
          have hc₂_fix : h₁.1 c₂ = c₂ := by
            rcases cube_eq_one_cases hc₂3 with rfl | rfl | rfl
            · exact map_one _
            · exact hζ₁
            · rw [map_pow, hζ₁]
          change (h₁.1 (h₂.1 (U0 k))) / U0 k = (h₁.1 (U0 k) / U0 k) * (h₂.1 (U0 k) / U0 k)
          rw [hce₂, map_mul, hc₂_fix]
          have hu := U0_ne_zero k
          field_simp [hu] }
    have hφ_inj : Function.Injective φ := by
      intro h₁ h₂ heq
      apply Subtype.ext
      obtain ⟨hi₁, hζ₁, hsM₁⟩ := (hmemN h₁.1).mp h₁.2
      obtain ⟨hi₂, hζ₂, hsM₂⟩ := (hmemN h₂.1).mp h₂.2
      have hUdiv : h₁.1 (U0 k) / U0 k = h₂.1 (U0 k) / U0 k :=
        congrArg (fun x : C3 => (x.1 : E0 k)) heq
      have hU : h₁.1 (U0 k) = h₂.1 (U0 k) :=
        (div_left_inj' (U0_ne_zero k)).mp hUdiv
      exact algEquiv_ext_gens (hi₁.trans hi₂.symm) (hζ₁.trans hζ₂.symm)
        (hsM₁.trans hsM₂.symm) hU
    have hcard_range : Nat.card N = Nat.card φ.range :=
      Nat.card_congr (Equiv.ofBijective (φ.rangeRestrict)
        ⟨fun a b h => hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩)
    rw [hcard_range, ← hC3_card]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hinv : ∃ τ : E0 k ≃ₐ[ℚ] E0 k, ∀ h ∈ N, τ * h * τ⁻¹ = h⁻¹ := by
    refine ⟨conjAut k, fun h hh => ?_⟩
    obtain ⟨hi, hζ, hsM⟩ := (hmemN h).mp hh
    obtain ⟨c, hc3, hce⟩ := hN_action h hh
    have hinvN : h⁻¹ ∈ N := N.inv_mem hh
    obtain ⟨hi', hζ', hsM'⟩ := (hmemN h⁻¹).mp hinvN
    have hc_fix : h c = c := by
      rcases cube_eq_one_cases hc3 with rfl | rfl | rfl
      · exact map_one _
      · exact hζ
      · rw [map_pow, hζ]
    have hconj_c : conjAut k c = c⁻¹ := by
      rcases cube_eq_one_cases hc3 with rfl | rfl | rfl
      · simp
      · simp [inv_eq_of_mul_eq_one_right (show zeta0 k * zeta0 k ^ 2 = 1 by
          rw [← pow_succ', zeta0_cube])]
      · simp only [map_pow, conjAut_zeta0, ← pow_mul]
        have h4 : zeta0 k ^ 4 = zeta0 k := by
          calc zeta0 k ^ 4 = zeta0 k ^ 3 * zeta0 k := by ring
            _ = zeta0 k := by rw [zeta0_cube, one_mul]
        rw [h4]
        exact (inv_eq_of_mul_eq_one_left (show zeta0 k * zeta0 k ^ 2 = 1 by
          rw [← pow_succ', zeta0_cube])).symm
    have hinv_U : h⁻¹ (U0 k) = c⁻¹ * U0 k := by
      apply h.injective
      change (h * h⁻¹) (U0 k) = h (c⁻¹ * U0 k)
      rw [mul_inv_cancel, AlgEquiv.one_apply, map_mul, hce]
      have hcinv_fix : h c⁻¹ = c⁻¹ := by rw [map_inv₀, hc_fix]
      rw [hcinv_fix, ← mul_assoc, inv_mul_cancel₀ (by
        intro h0; rw [h0] at hc3; norm_num at hc3), one_mul]
    rw [conjAut_inv]
    refine algEquiv_ext_gens ?_ ?_ ?_ ?_
    · change conjAut k (h (conjAut k (i0 k))) = h⁻¹ (i0 k)
      rw [conjAut_i0, map_neg, hi, map_neg, conjAut_i0, neg_neg, hi']
    · change conjAut k (h (conjAut k (zeta0 k))) = h⁻¹ (zeta0 k)
      rw [conjAut_zeta0, map_pow, hζ, map_pow, conjAut_zeta0, ← pow_mul, hζ']
      calc zeta0 k ^ 4 = zeta0 k ^ 3 * zeta0 k := by ring
        _ = zeta0 k := by rw [zeta0_cube, one_mul]
    · change conjAut k (h (conjAut k (sM0 k))) = h⁻¹ (sM0 k)
      rw [conjAut_sM0, hsM, conjAut_sM0, hsM']
    · change conjAut k (h (conjAut k (U0 k))) = h⁻¹ (U0 k)
      rw [conjAut_U0, map_mul, map_neg, hζ, hce, map_mul, map_mul, map_neg,
        conjAut_zeta0, hconj_c, conjAut_U0, hinv_U]
      calc -(zeta0 k ^ 2) * (c⁻¹ * (-zeta0 k * U0 k))
          = zeta0 k ^ 3 * c⁻¹ * U0 k := by ring
        _ = c⁻¹ * U0 k := by rw [zeta0_cube, one_mul]
  exact TwoBand.Volume.isRationalGroup_a274721 N hN_card hQ hinv

/-- For `k ≥ 1`, `M_val k = k² + 1` is not a rational square. -/
lemma not_isSquare_M_val_rat {k : ℕ} (hk : 1 ≤ k) (q : ℚ) : q ^ 2 ≠ (M_val k : ℚ) := by
  intro hq
  have h1 : (q.num : ℤ) ^ 2 = (M_val k : ℤ) * (q.den : ℤ) ^ 2 := by
    have h := congrArg (fun r : ℚ => r * (q.den : ℚ) ^ 2) hq
    have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hl : q ^ 2 * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by rw [← mul_pow, hmul]
    rw [hl] at h
    exact_mod_cast h
  have hnat : q.num.natAbs ^ 2 = M_val k * q.den ^ 2 := by
    have h2 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((M_val k * q.den ^ 2 : ℕ) : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq, h1]
    exact_mod_cast h2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hden_dvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨M_val k, by linarith⟩
  have hden_one : q.den ^ 2 = 1 :=
    Nat.eq_one_of_dvd_one ((hcop.pow 2 2).gcd_eq_one ▸ Nat.dvd_gcd hden_dvd dvd_rfl)
  rw [hden_one, mul_one] at hnat
  unfold M_val at hnat
  have hlt1 : k ^ 2 < q.num.natAbs ^ 2 := by omega
  have hlt2 : q.num.natAbs ^ 2 < (k + 1) ^ 2 := by nlinarith
  have hk1 : k < q.num.natAbs := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hk2 : q.num.natAbs < k + 1 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  omega

/-- For `k ≥ 1`, there exists an automorphism `γ ∈ Gal(E0 k / ℚ)` sending `√M ↦ -√M`. -/
theorem exists_aut_neg_sM0 {k : ℕ} (hk : 1 ≤ k) :
    ∃ γ : E0 k ≃ₐ[ℚ] E0 k, γ (sM0 k) = -sM0 k := by
  let pM : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (M_val k : ℚ)
  have hpM_deg : pM.natDegree = 2 := by dsimp [pM]; compute_degree!
  have hpM_monic : pM.Monic := by dsimp [pM]; monicity!
  have hirr : Irreducible pM := by
    rw [irreducible_iff]
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hpM_monic.ne_zero hab
      have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hpM_monic.ne_zero hab
      have hdeg := Polynomial.natDegree_mul ha0 hb0
      rw [← hab, hpM_deg] at hdeg
      by_cases ha : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h =>
          ha0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero]))
      · by_cases hb : b.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h =>
            hb0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero]))
        · exfalso
          have ha1 : a.natDegree = 1 := by omega
          let r : ℚ := -(a.coeff 0) / a.leadingCoeff
          have hlc : a.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
          have ha_eq : a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le |> fun h => by
              rw [Polynomial.leadingCoeff, ha1]; exact h
          have har : a.eval r = 0 := by
            rw [ha_eq]; simp [r]; field_simp [hlc]; ring
          have hpr : pM.eval r = 0 := by rw [hab, Polynomial.eval_mul, har, zero_mul]
          dsimp [pM] at hpr
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_C, sub_eq_zero] at hpr
          exact not_isSquare_M_val_rat hk r hpr
  have : Fact (Irreducible pM) := ⟨hirr⟩
  let i₁ : AdjoinRoot pM →ₐ[ℚ] E0 k :=
    AdjoinRoot.liftAlgHom pM (Algebra.ofId ℚ (E0 k)) (sM0 k) (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp [sM0_sq])
  let i₂ : AdjoinRoot pM →ₐ[ℚ] E0 k :=
    AdjoinRoot.liftAlgHom pM (Algebra.ofId ℚ (E0 k)) (-sM0 k) (by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp [sM0_sq])
  let _ : Algebra (AdjoinRoot pM) (E0 k) := i₁.toRingHom.toAlgebra
  have : IsScalarTower ℚ (AdjoinRoot pM) (E0 k) :=
    IsScalarTower.of_algebraMap_eq fun q => (i₁.commutes q).symm
  let γ := AlgEquiv.ofBijective (i₂.liftNormal (E0 k))
    (AlgHom.normal_bijective ℚ (E0 k) (E0 k) (i₂.liftNormal (E0 k)))
  refine ⟨γ, ?_⟩
  have h1 : algebraMap (AdjoinRoot pM) (E0 k) (AdjoinRoot.root pM) = sM0 k :=
    AdjoinRoot.liftAlgHom_root pM _ _ _
  have h2 : i₂ (AdjoinRoot.root pM) = -sM0 k :=
    AdjoinRoot.liftAlgHom_root pM _ _ _
  calc γ (sM0 k) = (i₂.liftNormal (E0 k)) (algebraMap (AdjoinRoot pM) (E0 k) (AdjoinRoot.root pM)) := by
        rw [h1]; rfl
    _ = algebraMap (E0 k) (E0 k) (i₂ (AdjoinRoot.root pM)) :=
        AlgHom.liftNormal_commutes i₂ (E0 k) (AdjoinRoot.root pM)
    _ = -sM0 k := by rw [h2]; rfl

/-! ## Section 2 · Hexagonal Hermitian Metric `L`, Mark `P`, and Global Height Upper Bound -/

/-- Explicit real 2×2 hexagonal metric factor `L` with `det L = 1` and
`L * Lᵀ = (2 / √3) * !![1, 1/2; 1/2, 1]` (`oeis-a274721-direct.tex` line 147). -/
def hexMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (2 / Real.sqrt 3), 0;
     Real.sqrt (2 / Real.sqrt 3) / 2, Real.sqrt (Real.sqrt 3 / 2)]

lemma hexMat_det : hexMat.det = 1 := by
  rw [hexMat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, sub_zero]
  rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)]
  have h : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3]
  rw [h, Real.sqrt_one]

lemma hexMat_mul_transpose :
    hexMat * hexMatᵀ = (2 / Real.sqrt 3) • !![(1 : ℝ), 1 / 2; 1 / 2, 1] := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have ha : Real.sqrt (2 / Real.sqrt 3) ^ 2 = 2 / Real.sqrt 3 :=
    Real.sq_sqrt (by positivity)
  have hc : Real.sqrt (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 / 2 :=
    Real.sq_sqrt (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    rw [Matrix.mul_apply, Fin.sum_univ_two] <;>
    dsimp [hexMat, Matrix.transpose_apply, smul_eq_mul]
  · linear_combination ha
  · linear_combination ha / 2
  · linear_combination ha / 2
  · have hsum : (2 / Real.sqrt 3) / 4 + Real.sqrt 3 / 2 = 2 / Real.sqrt 3 := by
      field_simp [h3pos.ne']; linarith [h3sq]
    linear_combination ha / 4 + hc + hsum

/-- Squared Euclidean norm `‖z 0‖² + ‖z 1‖²` on `ℂ²`. -/
def rowNormSq (z : Fin 2 → ℂ) : ℝ := ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2

/-- Squared hexagonal norm `‖z L‖₂²` on `ℂ²`. -/
def hexNormSq (z : Fin 2 → ℂ) : ℝ := rowNormSq (z ᵥ* hexMat.map Complex.ofReal)

/-- Hexagonal Hermitian inner product `⟨v L, w L⟩` on `ℂ²`. -/
def hexInner (v w : Fin 2 → ℂ) : ℂ :=
  (v ᵥ* hexMat.map Complex.ofReal) ⬝ᵥ star (w ᵥ* hexMat.map Complex.ofReal)

lemma hexNormSq_eq (z : Fin 2 → ℂ) :
    hexNormSq z = (2 / Real.sqrt 3) * (‖z 0‖ ^ 2 + (z 0 * starRingEnd ℂ (z 1)).re + ‖z 1‖ ^ 2) := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  set a : ℝ := Real.sqrt (2 / Real.sqrt 3)
  set c : ℝ := Real.sqrt (Real.sqrt 3 / 2)
  have ha : a ^ 2 = 2 / Real.sqrt 3 := Real.sq_sqrt (by positivity)
  have hc : c ^ 2 = Real.sqrt 3 / 2 := Real.sq_sqrt (by positivity)
  have hcomb : a ^ 2 / 4 + c ^ 2 = 2 / Real.sqrt 3 := by
    rw [ha, hc]; field_simp [h3pos.ne']; linarith [h3sq]
  have hv0 : (z ᵥ* hexMat.map Complex.ofReal) 0 = z 0 * (a : ℂ) + z 1 * ((a / 2 : ℝ) : ℂ) := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hexMat, a]
  have hv1 : (z ᵥ* hexMat.map Complex.ofReal) 1 = z 1 * (c : ℂ) := by
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hexMat, c]
  unfold hexNormSq rowNormSq
  rw [hv0, hv1, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  linear_combination
    ((z 0).re ^ 2 + (z 0).im ^ 2 + (z 0).re * (z 1).re + (z 0).im * (z 1).im) * ha +
    ((z 1).re ^ 2 + (z 1).im ^ 2) * hcomb

lemma hexNormSq_nonneg (z : Fin 2 → ℂ) : 0 ≤ hexNormSq z := by
  unfold hexNormSq rowNormSq; positivity

lemma hexNormSq_pos {z : Fin 2 → ℂ} (hz : z ≠ 0) : 0 < hexNormSq z := by
  rw [hexNormSq_eq]
  have h3pos : (0 : ℝ) < 2 / Real.sqrt 3 := by positivity
  refine mul_pos h3pos ?_
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hquad :
      (z 0).re * (z 0).re + (z 0).im * (z 0).im +
        ((z 0).re * (z 1).re - (z 0).im * -(z 1).im) +
        ((z 1).re * (z 1).re + (z 1).im * (z 1).im) =
      ((z 0).re + (z 1).re / 2) ^ 2 + ((z 0).im + (z 1).im / 2) ^ 2 +
        (3 / 4) * ((z 1).re ^ 2 + (z 1).im ^ 2) := by ring
  rw [hquad]
  by_contra hle
  push Not at hle
  have h1 : (z 1).re = 0 := by nlinarith
  have h2 : (z 1).im = 0 := by nlinarith
  have h3 : (z 0).re = 0 := by nlinarith
  have h4 : (z 0).im = 0 := by nlinarith
  apply hz
  funext j
  fin_cases j
  · exact Complex.ext h3 h4
  · exact Complex.ext h1 h2

lemma hexNormSq_smul (c : ℂ) (z : Fin 2 → ℂ) : hexNormSq (c • z) = ‖c‖ ^ 2 * hexNormSq z := by
  rw [hexNormSq_eq, hexNormSq_eq]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, map_mul]
  have hre : (c * z 0 * ((starRingEnd ℂ) c * (starRingEnd ℂ) (z 1))).re =
      ‖c‖ ^ 2 * (z 0 * (starRingEnd ℂ) (z 1)).re := by
    have hmul : c * z 0 * ((starRingEnd ℂ) c * (starRingEnd ℂ) (z 1)) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (z 0 * (starRingEnd ℂ) (z 1)) := by
      rw [Complex.sq_norm, ← Complex.mul_conj]
      ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  ring

lemma hexNormSq_int (a b : ℤ) :
    hexNormSq ![(a : ℂ), (b : ℂ)] =
      (2 / Real.sqrt 3) * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2) := by
  rw [hexNormSq_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_intCast, map_intCast,
    ← Int.cast_mul, Complex.intCast_re, sq_abs]

private lemma complex_root_zeta_re_im {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ζ.re = -(1 / 2 : ℝ) ∧ ζ.im ^ 2 = 3 / 4 := by
  have hsq : (2 * ζ + 1) ^ 2 = -3 := by linear_combination 4 * hζ
  have hre := congrArg Complex.re hsq
  have him := congrArg Complex.im hsq
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat] at hre him
  have him_prod : (2 * ζ.re + 1) * (2 * ζ.im) = 0 := by linarith
  have h2re : 2 * ζ.re + 1 = 0 := by
    rcases mul_eq_zero.mp him_prod with h1 | h2
    · exact h1
    · exfalso; nlinarith
  exact ⟨by linarith, by nlinarith⟩

/-- Orthogonality of `(1, ζ)` and `(-1, -ζ²)` in the hexagonal Hermitian metric. -/
theorem hexInner_mark_coeffs_eq_zero {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    hexInner ![1, ζ] ![-1, -ζ ^ 2] = 0 := by
  obtain ⟨hre, _⟩ := complex_root_zeta_re_im hζ
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  set a : ℝ := Real.sqrt (2 / Real.sqrt 3)
  set c : ℝ := Real.sqrt (Real.sqrt 3 / 2)
  have ha : a ^ 2 = 2 / Real.sqrt 3 := Real.sq_sqrt (by positivity)
  have hc : c ^ 2 = Real.sqrt 3 / 2 := Real.sq_sqrt (by positivity)
  have hcomb : a ^ 2 / 4 + c ^ 2 = 2 / Real.sqrt 3 := by
    rw [ha, hc]; field_simp [h3pos.ne']; linarith [h3sq]
  have hζ2 : ζ ^ 2 = -(ζ + 1) := by linear_combination hζ
  have hstar_ζ : starRingEnd ℂ ζ = -(ζ + 1) := by
    apply Complex.ext
    · simp only [Complex.conj_re, Complex.neg_re, Complex.add_re, Complex.one_re]; linarith
    · simp only [Complex.conj_im, Complex.neg_im, Complex.add_im, Complex.one_im]; ring
  have hstar_ζ2 : starRingEnd ℂ (ζ ^ 2) = ζ := by
    rw [hζ2, map_neg, map_add, map_one, hstar_ζ]; ring
  unfold hexInner
  simp only [dotProduct, Matrix.vecMul, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
    hexMat, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_mul, map_neg, map_one,
    Complex.ofReal_zero, Complex.conj_ofReal, hstar_ζ2]
  change (1 * (a : ℂ) + ζ * ((a / 2 : ℝ) : ℂ)) * (-1 * (a : ℂ) + -ζ * ((a / 2 : ℝ) : ℂ)) +
      (1 * 0 + ζ * (c : ℂ)) * (-1 * 0 + -ζ * (c : ℂ)) = 0
  have hrew : (1 * (a : ℂ) + ζ * ((a / 2 : ℝ) : ℂ)) * (-1 * (a : ℂ) + -ζ * ((a / 2 : ℝ) : ℂ)) +
      (1 * 0 + ζ * (c : ℂ)) * (-1 * 0 + -ζ * (c : ℂ)) =
      -((a : ℂ) ^ 2) * (1 + ζ) - ((a : ℂ) ^ 2 / 4 + (c : ℂ) ^ 2) * ζ ^ 2 := by
    push_cast; ring
  rw [hrew]
  have haC : (a : ℂ) ^ 2 = ((2 / Real.sqrt 3 : ℝ) : ℂ) := by exact_mod_cast ha
  have hcombC : (a : ℂ) ^ 2 / 4 + (c : ℂ) ^ 2 = ((2 / Real.sqrt 3 : ℝ) : ℂ) := by
    exact_mod_cast hcomb
  rw [hcombC, haC]
  linear_combination -((2 / Real.sqrt 3 : ℝ) : ℂ) * hζ

lemma hexNormSq_mark_coeff0 {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    hexNormSq ![1, ζ] = Real.sqrt 3 := by
  obtain ⟨hre, him⟩ := complex_root_zeta_re_im hζ
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [hexNormSq_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, one_pow, one_mul,
    Complex.conj_re, Complex.sq_norm, Complex.normSq_apply]
  have hval : 1 + ζ.re + (ζ.re * ζ.re + ζ.im * ζ.im) = 3 / 2 := by nlinarith
  rw [hval]
  field_simp [h3pos.ne']
  linarith [h3sq]

lemma hexNormSq_mark_coeff1 {ζ : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    hexNormSq ![-1, -ζ ^ 2] = Real.sqrt 3 := by
  have hζ2 : (ζ ^ 2) ^ 2 + ζ ^ 2 + 1 = 0 := by
    have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
    linear_combination ζ * h3 + hζ
  have hneg : ![-1, -ζ ^ 2] = (-1 : ℂ) • ![1, ζ ^ 2] := by
    funext j; fin_cases j <;> simp
  rw [hneg, hexNormSq_smul, norm_neg, norm_one, one_pow, one_mul, hexNormSq_mark_coeff0 hζ2]

/-- Exact squared hexagonal norm of `σ(P) = (1 - u, ζ - ζ² u)`:
`‖σ(P) L‖₂² = √3 * (1 + ‖u‖²)` (`oeis-a274721-direct.tex` line 150). -/
theorem hexNormSq_mark_embed {ζ u : ℂ} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    hexNormSq ![1 - u, ζ - ζ ^ 2 * u] = Real.sqrt 3 * (1 + ‖u‖ ^ 2) := by
  obtain ⟨hre, him⟩ := complex_root_zeta_re_im hζ
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hζ2 : ζ ^ 2 = -(ζ + 1) := by linear_combination hζ
  rw [hexNormSq_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hζ2, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
  have hinner :
      (1 - u.re) * (1 - u.re) + (0 - u.im) * (0 - u.im) +
        ((1 - u.re) * (ζ.re - (-(ζ.re + 1) * u.re - -(ζ.im + 0) * u.im)) -
          (0 - u.im) * -(ζ.im - (-(ζ.re + 1) * u.im + -(ζ.im + 0) * u.re))) +
        ((ζ.re - (-(ζ.re + 1) * u.re - -(ζ.im + 0) * u.im)) *
          (ζ.re - (-(ζ.re + 1) * u.re - -(ζ.im + 0) * u.im)) +
         (ζ.im - (-(ζ.re + 1) * u.im + -(ζ.im + 0) * u.re)) *
          (ζ.im - (-(ζ.re + 1) * u.im + -(ζ.im + 0) * u.re))) =
      (3 / 2) * (1 + (u.re * u.re + u.im * u.im)) := by
    have h1 : ζ.re = -(1 / 2 : ℝ) := hre
    rw [h1]
    linear_combination (1 + 2 * u.re + u.re ^ 2 + u.im ^ 2) * him
  rw [hinner]
  have h3frac : 2 / Real.sqrt 3 * (3 / 2 : ℝ) = Real.sqrt 3 := by
    field_simp [h3pos.ne']; linarith [h3sq]
  calc 2 / Real.sqrt 3 * (3 / 2 * (1 + (u.re * u.re + u.im * u.im)))
      = (2 / Real.sqrt 3 * (3 / 2)) * (1 + (u.re * u.re + u.im * u.im)) := by ring
    _ = Real.sqrt 3 * (1 + (u.re * u.re + u.im * u.im)) := by rw [h3frac]

/-- Hadamard determinant inequality for the determinant-1 hexagonal metric `hexMat`:
`‖det !![x; y]‖ ≤ ‖x L‖₂ * ‖y L‖₂`. -/
theorem norm_det_le_hexNorm (x y : Fin 2 → ℂ) :
    ‖x 0 * y 1 - x 1 * y 0‖ ≤ Real.sqrt (hexNormSq x) * Real.sqrt (hexNormSq y) := by
  let x' : Fin 2 → ℂ := x ᵥ* hexMat.map Complex.ofReal
  let y' : Fin 2 → ℂ := y ᵥ* hexMat.map Complex.ofReal
  have hdet : x' 0 * y' 1 - x' 1 * y' 0 = x 0 * y 1 - x 1 * y 0 := by
    have hd : ((hexMat.det : ℝ) : ℂ) = 1 := by rw [hexMat_det, Complex.ofReal_one]
    have hmat : x' 0 * y' 1 - x' 1 * y' 0 = (x 0 * y 1 - x 1 * y 0) * ((hexMat.det : ℝ) : ℂ) := by
      simp only [x', y', Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Matrix.det_fin_two, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    rw [hmat, hd, mul_one]
  rw [← hdet, ← Real.sqrt_mul (hexNormSq_nonneg x)]
  refine Real.le_sqrt_of_sq_le ?_
  change ‖x' 0 * y' 1 - x' 1 * y' 0‖ ^ 2 ≤ (‖x' 0‖ ^ 2 + ‖x' 1‖ ^ 2) * (‖y' 0‖ ^ 2 + ‖y' 1‖ ^ 2)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  nlinarith [sq_nonneg ((x' 0).re * (y' 0).re + (x' 0).im * (y' 0).im +
      (x' 1).re * (y' 1).re + (x' 1).im * (y' 1).im),
    sq_nonneg ((x' 0).im * (y' 0).re - (x' 0).re * (y' 0).im +
      (x' 1).im * (y' 1).re - (x' 1).re * (y' 1).im)]

/-! ### Global Hexagonal Height `hHex` and Height Bound for `markP` -/

/-- Global hexagonal projective height (`oeis-a274721-direct.tex` lines 102–103):
`h_L([X]) = (1/[K:ℚ]) ∑_{σ:K→ℂ} log ‖σ(X) L‖₂ + ∑_{v fin} n_v log max_j |X_j|_v`. -/
def hHex {K : Type*} [Field K] [NumberField K] (X : Fin 2 → K) : ℝ :=
  (𝔼 σ : K →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (X j)))) +
    ∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1)))

lemma max_abv_pos_of_ne_zero {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {X : Fin 2 → K} (hX : X ≠ 0) :
    0 < max (v.abv (X 0)) (v.abv (X 1)) := by
  by_contra hle
  push Not at hle
  have h0 : v.abv (X 0) = 0 := le_antisymm ((le_max_left _ _).trans hle) (v.abv.nonneg _)
  have h1 : v.abv (X 1) = 0 := le_antisymm ((le_max_right _ _).trans hle) (v.abv.nonneg _)
  apply hX
  funext j
  fin_cases j
  · exact v.abv.eq_zero.mp h0
  · exact v.abv.eq_zero.mp h1

lemma hasFiniteSupport_fin_log_max {K : Type*} [Field K] [NumberField K]
    {X : Fin 2 → K} (hX : X ≠ 0) :
    Function.HasFiniteSupport
      (fun v : FinPlace K => v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1)))) := by
  have hfin : ∀ j : Fin 2, X j ≠ 0 → Set.Finite {v : FinPlace K | v.abv (X j) ≠ 1} := fun j hj => by
    have hm := Place.hasFiniteMulSupport hj
    exact (hm.preimage Place.fin_injective.injOn)
  have hsub : Function.support
      (fun v : FinPlace K => v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1)))) ⊆
      (if h0 : X 0 ≠ 0 then {v : FinPlace K | v.abv (X 0) ≠ 1} else ∅) ∪
      (if h1 : X 1 ≠ 0 then {v : FinPlace K | v.abv (X 1) ≠ 1} else ∅) := by
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have hmax1 : max (v.abv (X 0)) (v.abv (X 1)) = 1 := by
      by_cases h0 : X 0 = 0
      · have h1 : X 1 ≠ 0 := by
          intro h1; apply hX; funext j; fin_cases j <;> assumption
        have hv1 : v.abv (X 1) = 1 := by
          have := hnot.2; simp [h1] at this; exact this
        simp [h0, hv1]
      · have hv0 : v.abv (X 0) = 1 := by
          have := hnot.1; simp [h0] at this; exact this
        by_cases h1 : X 1 = 0
        · simp [h1, hv0]
        · have hv1 : v.abv (X 1) = 1 := by
            have := hnot.2; simp [h1] at this; exact this
          simp [hv0, hv1]
    exact hv (by simp [hmax1])
  refine Set.Finite.subset (Set.Finite.union ?_ ?_) hsub
  · split_ifs with h0
    · exact hfin 0 h0
    · exact Set.finite_empty
  · split_ifs with h1
    · exact hfin 1 h1
    · exact Set.finite_empty

/-- Projective invariance `hHex (c • X) = hHex X` for `c ≠ 0` and `X ≠ 0`. -/
theorem hHex_smul {K : Type*} [Field K] [NumberField K]
    {X : Fin 2 → K} (hX : X ≠ 0) {c : K} (hc : c ≠ 0) :
    hHex (c • X) = hHex X := by
  unfold hHex
  have harch :
      (𝔼 σ : K →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ ((c • X) j)))) =
      (𝔼 σ : K →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (X j)))) +
        (𝔼 σ : K →+* ℂ, Real.log ‖σ c‖) := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun σ _ => ?_
    have hvec : (fun j : Fin 2 => σ ((c • X) j)) = σ c • (fun j => σ (X j)) := by
      funext j; simp
    have hpos_x : 0 < hexNormSq (fun j => σ (X j)) := by
      apply hexNormSq_pos
      intro h0
      apply hX
      funext j
      exact σ.injective ((congrFun h0 j).trans (map_zero σ).symm)
    have hpos_c : 0 < ‖σ c‖ := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hc)
    rw [hvec, hexNormSq_smul, Real.log_mul (pow_pos hpos_c 2).ne' hpos_x.ne', Real.log_pow]
    push_cast; ring
  have hfin_supp_c : Function.HasFiniteSupport (fun v : FinPlace K => v.place.weight * Real.log (v.abv c)) := by
    have hm := Place.hasFiniteMulSupport hc
    refine (hm.preimage Place.fin_injective.injOn).subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    intro h1
    change v.abv c = 1 at h1
    exact hv (by rw [h1, Real.log_one, mul_zero])
  have hfin :
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv ((c • X) 0)) (v.abv ((c • X) 1)))) =
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1)))) +
        ∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv c) := by
    rw [← finsum_add_distrib (hasFiniteSupport_fin_log_max hX) hfin_supp_c]
    refine finsum_congr fun v => ?_
    have hc_pos : 0 < v.abv c := v.abv.pos hc
    have hmax_pos : 0 < max (v.abv (X 0)) (v.abv (X 1)) := max_abv_pos_of_ne_zero v hX
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← mul_max_of_nonneg _ _ hc_pos.le]
    rw [Real.log_mul hc_pos.ne' hmax_pos.ne']
    ring
  have hprod :
      (𝔼 σ : K →+* ℂ, Real.log ‖σ c‖) +
        ∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv c) = 0 := by
    have hinf_eq : (𝔼 σ : K →+* ℂ, Real.log ‖σ c‖) =
        ∑ᶠ v : Place K, if v.base = none then v.weight * Real.log (v.abv c) else 0 := by
      have h := Emb.expect_place (K := K) none (fun v => Real.log (v.abv c))
      rw [← h]; rfl
    have hsupp_all : Function.HasFiniteSupport (fun v : Place K => v.weight * Real.log (v.abv c)) := by
      refine (Place.hasFiniteMulSupport hc).subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq] at hv
      intro h1
      change v.abv c = 1 at h1
      exact hv (by rw [h1, Real.log_one, mul_zero])
    have hfin_eq : (∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv c)) =
        ∑ᶠ v : Place K, if v.base ≠ none then v.weight * Real.log (v.abv c) else 0 := by
      have hsub_supp : Function.HasFiniteSupport
          (fun v : Place K => if v.base ≠ none then v.weight * Real.log (v.abv c) else 0) :=
        hsupp_all.subset fun v hv => by
          simp only [Function.mem_support, ne_eq] at hv ⊢
          intro h0; exact hv (by simp [h0])
      rw [Place.finsum_split hsub_supp]
      have hinf0 : (∑ w : InfinitePlace K,
          if (Place.inf w).base ≠ none then (Place.inf w).weight * Real.log ((Place.inf w).abv c) else 0) = 0 := by
        simp
      rw [hinf0, zero_add]
      refine finsum_congr fun v => ?_
      simp
    have hpf := Place.product_formula c
    have hsupp1 : Function.HasFiniteSupport
        (fun v : Place K => if v.base = none then v.weight * Real.log (v.abv c) else 0) :=
      hsupp_all.subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢
        intro h0; exact hv (by simp [h0])
    have hsupp2 : Function.HasFiniteSupport
        (fun v : Place K => if v.base ≠ none then v.weight * Real.log (v.abv c) else 0) :=
      hsupp_all.subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢
        intro h0; exact hv (by simp [h0])
    rw [hinf_eq, hfin_eq, ← finsum_add_distrib hsupp1 hsupp2]
    calc ∑ᶠ v : Place K,
          ((if v.base = none then v.weight * Real.log (v.abv c) else 0) +
           (if v.base ≠ none then v.weight * Real.log (v.abv c) else 0))
        = ∑ᶠ v : Place K, v.weight * Real.log (v.abv c) := by
          refine finsum_congr fun v => ?_
          by_cases h : v.base = none <;> simp [h]
      _ = 0 := hpf
  rw [harch, hfin]
  linarith

/-- Exact hexagonal height of any primitive integer row `(a, b) ∈ ℤ²` (`IsCoprime a b`):
`hHex (a, b) = (1/2) * log ((2/√3) * (a² + a b + b²))`. -/
theorem hHex_primitive_int {K : Type*} [Field K] [NumberField K]
    {a b : ℤ} (hcop : IsCoprime a b) :
    hHex (K := K) ![(a : K), (b : K)] =
      (1 / 2 : ℝ) * Real.log ((2 / Real.sqrt 3) * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2)) := by
  unfold hHex
  have hfin0 : ∀ v : FinPlace K, max (v.abv (a : K)) (v.abv (b : K)) = 1 := by
    intro v
    apply le_antisymm
    · exact max_le (v.abv_le_one (a : 𝓞 K)) (v.abv_le_one (b : 𝓞 K))
    · obtain ⟨u, w, huw⟩ := hcop
      have huwK : (u : K) * (a : K) + (w : K) * (b : K) = 1 := by exact_mod_cast huw
      have h1 : (1 : ℝ) = v.abv ((u : K) * (a : K) + (w : K) * (b : K)) := by
        rw [huwK, map_one]
      rw [h1]
      refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one (u : 𝓞 K))).trans
          (le_max_left _ _)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one (w : 𝓞 K))).trans
          (le_max_right _ _)
  have hfin_zero :
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv (a : K)) (v.abv (b : K)))) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    rw [hfin0 v, Real.log_one, mul_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hfin_zero, add_zero]
  have hconst : ∀ σ : K →+* ℂ,
      (1 / 2 : ℝ) * Real.log (hexNormSq (fun j : Fin 2 => σ (![(a : K), (b : K)] j))) =
        (1 / 2 : ℝ) * Real.log ((2 / Real.sqrt 3) * ((a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2)) := by
    intro σ
    have hvec : (fun j : Fin 2 => σ (![(a : K), (b : K)] j)) = ![(a : ℂ), (b : ℂ)] := by
      funext j; fin_cases j <;> simp
    rw [hvec, hexNormSq_int]
  simp_rw [hconst]
  exact Finset.expect_const (Finset.univ_nonempty (α := K →+* ℂ)) _

/-- The mark `P = (1 - U, ζ - ζ² U) ∈ (E0 k)²` (`oeis-a274721-direct.tex` line 148). -/
def markP (k : ℕ) : Fin 2 → E0 k := ![1 - U0 k, zeta0 k - zeta0 k ^ 2 * U0 k]

lemma markP_ne_zero (k : ℕ) : markP k ≠ 0 := by
  intro h
  have h0 : 1 - U0 k = 0 := congrFun h 0
  have h1 : zeta0 k - zeta0 k ^ 2 * U0 k = 0 := congrFun h 1
  have hU : U0 k = 1 := (sub_eq_zero.mp h0).symm
  rw [hU, mul_one] at h1
  have hζ : zeta0 k = zeta0 k ^ 2 := sub_eq_zero.mp h1
  have hmul : zeta0 k * (1 - zeta0 k) = 0 := by linear_combination hζ
  rcases mul_eq_zero.mp hmul with hz | hz
  · exact zeta0_ne_zero k hz
  · exact zeta0_ne_one k (sub_eq_zero.mp hz).symm

/-- For every complex embedding `σ : E0 k →+* ℂ`, `‖σ(U)‖ = δ^{1/3}` or `δ^{-1/3}`. -/
theorem norm_embed_U0_cases (k : ℕ) (σ : E0 k →+* ℂ) :
    (σ (sM0 k) = sqrtMC k ∧ ‖σ (U0 k)‖ = deltaR k ^ (1 / 3 : ℝ)) ∨
    (σ (sM0 k) = -sqrtMC k ∧ ‖σ (U0 k)‖ = (deltaR k ^ (1 / 3 : ℝ))⁻¹) := by
  have hi_sq : σ (i0 k) ^ 2 = -1 := by rw [← map_pow, i0_sq, map_neg, map_one]
  have hi_norm : ‖σ (i0 k)‖ = 1 := by
    have h := congrArg norm hi_sq
    rw [norm_pow, norm_neg, norm_one] at h
    nlinarith [norm_nonneg (σ (i0 k))]
  have hsM_sq : σ (sM0 k) ^ 2 = sqrtMC k ^ 2 := by
    rw [← map_pow, sM0_sq, map_natCast, sqrtMC_sq]
  have hU3 : ‖σ (U0 k)‖ ^ 3 = ‖(k : ℂ) + σ (sM0 k)‖ := by
    rw [← norm_pow, ← map_pow, U0_cube, map_mul, norm_mul, hi_norm, one_mul, delta0, map_add,
      map_natCast]
  have hrpow3 : ∀ r : ℝ, 0 < r → (r ^ (1 / 3 : ℝ)) ^ 3 = r := fun r hr => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  have hpow_inj : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 3 = y ^ 3 → x = y := fun x y hx hy h => by
    have hfac : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx hy]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsM_sq with hsM | hsM
  · left
    refine ⟨hsM, ?_⟩
    rw [hsM] at hU3
    have hnorm : ‖(k : ℂ) + sqrtMC k‖ = deltaR k := by
      have hcast : (k : ℂ) + sqrtMC k = ((deltaR k : ℝ) : ℂ) := by
        unfold deltaR sqrtMC; push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (deltaR_pos k).le]
    rw [hnorm] at hU3
    exact hpow_inj _ _ (norm_nonneg _) (Real.rpow_nonneg (deltaR_pos k).le _)
      (hU3.trans (hrpow3 (deltaR k) (deltaR_pos k)).symm)
  · right
    refine ⟨hsM, ?_⟩
    rw [hsM] at hU3
    have hconj_pos : 0 < Real.sqrt (M_val k : ℝ) - (k : ℝ) := by
      have h1 := deltaR_mul_conj k
      have h2 := deltaR_pos k
      nlinarith
    have hnorm : ‖(k : ℂ) + -sqrtMC k‖ = (deltaR k)⁻¹ := by
      have hcast : (k : ℂ) + -sqrtMC k = -(((Real.sqrt (M_val k : ℝ) - (k : ℝ) : ℝ) : ℂ)) := by
        unfold sqrtMC; push_cast; ring
      rw [hcast, norm_neg, Complex.norm_real, Real.norm_of_nonneg hconj_pos.le]
      exact inv_eq_of_mul_eq_one_right (deltaR_mul_conj k) |>.symm
    rw [hnorm] at hU3
    have hinv3 : ((deltaR k ^ (1 / 3 : ℝ))⁻¹) ^ 3 = (deltaR k)⁻¹ := by
      rw [inv_pow, hrpow3 (deltaR k) (deltaR_pos k)]
    exact hpow_inj _ _ (norm_nonneg _) (inv_nonneg.mpr (Real.rpow_nonneg (deltaR_pos k).le _))
      (hU3.trans hinv3.symm)

theorem norm_embed_U0_ne_one {k : ℕ} (hk : 1 ≤ k) (σ : E0 k →+* ℂ) : ‖σ (U0 k)‖ ≠ 1 := by
  have hlt : 1 < deltaR k ^ (1 / 3 : ℝ) :=
    Real.one_lt_rpow (one_lt_deltaR hk) (by norm_num)
  rcases norm_embed_U0_cases k σ with ⟨_, h⟩ | ⟨_, h⟩
  · rw [h]; exact hlt.ne'
  · rw [h]; exact (inv_lt_one_of_one_lt₀ hlt).ne

/-- Exact global height bound for `markP k`:
`hHex (markP k) ≤ (1/4) log 3 + (1/2) log(δ^{1/3} + δ^{-1/3})` (`oeis-a274721-direct.tex` L152). -/
theorem hHex_markP_le_exact {k : ℕ} (hk : 1 ≤ k) :
    hHex (markP k) ≤
      (1 / 4 : ℝ) * Real.log 3 +
        (1 / 2 : ℝ) * Real.log (deltaR k ^ (1 / 3 : ℝ) + (deltaR k ^ (1 / 3 : ℝ))⁻¹) := by
  unfold hHex
  have hfin_nonpos :
      (∑ᶠ v : FinPlace (E0 k),
        v.place.weight * Real.log (max (v.abv (markP k 0)) (v.abv (markP k 1)))) ≤ 0 := by
    have hle0 : ∀ v : FinPlace (E0 k),
        v.place.weight * Real.log (max (v.abv (markP k 0)) (v.abv (markP k 1))) ≤ 0 := by
      intro v
      have h0 : IsIntegral ℤ (markP k 0) :=
        (isIntegral_one (R := ℤ)).sub (isIntegral_U0 k)
      have h1 : IsIntegral ℤ (markP k 1) :=
        (isIntegral_zeta0 k).sub (((isIntegral_zeta0 k).pow 2).mul (isIntegral_U0 k))
      have hm : max (v.abv (markP k 0)) (v.abv (markP k 1)) ≤ 1 :=
        max_le ((FinPlace.isIntegral_iff _).mp h0 v) ((FinPlace.isIntegral_iff _).mp h1 v)
      exact mul_nonpos_of_nonneg_of_nonpos v.place.weight_pos.le
        (Real.log_nonpos (max_abv_pos_of_ne_zero v (markP_ne_zero k)).le hm)
    rw [finsum_eq_sum _ (hasFiniteSupport_fin_log_max (markP_ne_zero k))]
    exact Finset.sum_nonpos fun v _ => hle0 v
  -- Pair each embedding `σ` with `σ.comp γ` where `γ (sM0 k) = -sM0 k`.
  obtain ⟨γ, hγ⟩ := exists_aut_neg_sM0 hk
  let b : ℝ := deltaR k ^ (1 / 3 : ℝ)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (deltaR_pos k) _
  have hpair : ∀ σ : E0 k →+* ℂ,
      (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (markP k j))) +
      (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => (σ.comp γ.toRingHom) (markP k j))) =
      2 * ((1 / 4 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (b + b⁻¹)) := by
    intro σ
    have heval : ∀ τ : E0 k →+* ℂ,
        hexNormSq (fun j => τ (markP k j)) = Real.sqrt 3 * (1 + ‖τ (U0 k)‖ ^ 2) := fun τ => by
      have hvec : (fun j : Fin 2 => τ (markP k j)) =
          ![1 - τ (U0 k), τ (zeta0 k) - τ (zeta0 k) ^ 2 * τ (U0 k)] := by
        funext j; fin_cases j <;> simp [markP]
      have hζ : τ (zeta0 k) ^ 2 + τ (zeta0 k) + 1 = 0 := by
        have := congrArg τ (zeta0_sq_add k); simpa using this
      rw [hvec, hexNormSq_mark_embed hζ]
    rw [heval σ, heval (σ.comp γ.toRingHom)]
    have hprod_norm :
        (1 + ‖σ (U0 k)‖ ^ 2) * (1 + ‖(σ.comp γ.toRingHom) (U0 k)‖ ^ 2) = (b + b⁻¹) ^ 2 := by
      have hneg_ne : sqrtMC k ≠ -sqrtMC k := by
        intro h
        have h2 : sqrtMC k = 0 := by linear_combination h / 2
        have hsq := sqrtMC_sq k
        rw [h2, zero_pow two_ne_zero] at hsq
        exact Nat.cast_ne_zero.mpr (M_val_ne_zero k) hsq.symm
      rcases norm_embed_U0_cases k σ with ⟨hs, hu⟩ | ⟨hs, hu⟩
      · have hu_b : ‖σ (U0 k)‖ = b := hu
        have hs' : (σ.comp γ.toRingHom) (sM0 k) = -sqrtMC k := by
          simp [hγ, hs]
        have hu' : ‖(σ.comp γ.toRingHom) (U0 k)‖ = b⁻¹ := by
          rcases norm_embed_U0_cases k (σ.comp γ.toRingHom) with ⟨hbad, _⟩ | ⟨_, hok⟩
          · exact (hneg_ne (hbad.symm.trans hs')).elim
          · exact hok
        rw [hu_b, hu']; field_simp [hb_pos.ne']; ring
      · have hu_b : ‖σ (U0 k)‖ = b⁻¹ := hu
        have hs' : (σ.comp γ.toRingHom) (sM0 k) = sqrtMC k := by
          simp [hγ, hs]
        have hu' : ‖(σ.comp γ.toRingHom) (U0 k)‖ = b := by
          rcases norm_embed_U0_cases k (σ.comp γ.toRingHom) with ⟨_, hok⟩ | ⟨hbad, _⟩
          · exact hok
          · exact (hneg_ne (hs'.symm.trans hbad)).elim
        rw [hu_b, hu']; field_simp [hb_pos.ne']; ring
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hp1 : 0 < Real.sqrt 3 * (1 + ‖σ (U0 k)‖ ^ 2) := by positivity
    have hp2 : 0 < Real.sqrt 3 * (1 + ‖(σ.comp γ.toRingHom) (U0 k)‖ ^ 2) := by positivity
    have hmul : (Real.sqrt 3 * (1 + ‖σ (U0 k)‖ ^ 2)) *
        (Real.sqrt 3 * (1 + ‖(σ.comp γ.toRingHom) (U0 k)‖ ^ 2)) = 3 * (b + b⁻¹) ^ 2 := by
      have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      calc _ = (Real.sqrt 3 * Real.sqrt 3) *
              ((1 + ‖σ (U0 k)‖ ^ 2) * (1 + ‖(σ.comp γ.toRingHom) (U0 k)‖ ^ 2)) := by ring
        _ = 3 * (b + b⁻¹) ^ 2 := by rw [hsq3, hprod_norm]
    have hlog_sum :
        Real.log (Real.sqrt 3 * (1 + ‖σ (U0 k)‖ ^ 2)) +
          Real.log (Real.sqrt 3 * (1 + ‖(σ.comp γ.toRingHom) (U0 k)‖ ^ 2)) =
        Real.log 3 + 2 * Real.log (b + b⁻¹) := by
      rw [← Real.log_mul hp1.ne' hp2.ne', hmul,
        Real.log_mul (by norm_num) (pow_pos (add_pos hb_pos (inv_pos.mpr hb_pos)) 2).ne',
        Real.log_pow]
      push_cast; ring
    linarith
  have hbij : (𝔼 σ : E0 k →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (markP k j)))) =
      𝔼 σ : E0 k →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => (σ.comp γ.toRingHom) (markP k j))) := by
    let e : (E0 k →+* ℂ) ≃ (E0 k →+* ℂ) :=
      { toFun := fun σ => σ.comp γ.toRingHom
        invFun := fun σ => σ.comp γ.symm.toRingHom
        left_inv := fun σ => by ext x; simp
        right_inv := fun σ => by ext x; simp }
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
    congr 1
    exact (Equiv.sum_comp e _).symm
  have harch_eq :
      (𝔼 σ : E0 k →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (markP k j)))) =
        (1 / 4 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (b + b⁻¹) := by
    have h2 : 2 * (𝔼 σ : E0 k →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (markP k j)))) =
        2 * ((1 / 4 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (b + b⁻¹)) := by
      calc 2 * (𝔼 σ : E0 k →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (markP k j))))
          = (𝔼 σ : E0 k →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (markP k j)))) +
            (𝔼 σ : E0 k →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => (σ.comp γ.toRingHom) (markP k j)))) := by
              rw [← hbij]; ring
        _ = 𝔼 σ : E0 k →+* ℂ,
              ((1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (markP k j))) +
               (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => (σ.comp γ.toRingHom) (markP k j)))) :=
              (Finset.expect_add_distrib ..).symm
        _ = 𝔼 _σ : E0 k →+* ℂ, 2 * ((1 / 4 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (b + b⁻¹)) :=
              Finset.expect_congr rfl fun σ _ => hpair σ
        _ = 2 * ((1 / 4 : ℝ) * Real.log 3 + (1 / 2 : ℝ) * Real.log (b + b⁻¹)) :=
              Finset.expect_const (Finset.univ_nonempty (α := E0 k →+* ℂ)) _
    linarith
  linarith

/-- Explicit strict global height upper bound: `hHex (markP k) < (1/12) log M + 2`
(`oeis-a274721-direct.tex` line 152). -/
theorem hHex_markP_lt {k : ℕ} (hk : 1 ≤ k) :
    hHex (markP k) < (1 / 12 : ℝ) * Real.log (M_val k : ℝ) + 2 := by
  have hex := hHex_markP_le_exact hk
  set b : ℝ := deltaR k ^ (1 / 3 : ℝ)
  have hb1 : 1 < b := Real.one_lt_rpow (one_lt_deltaR hk) (by norm_num)
  have hb_inv : b⁻¹ < b := (inv_lt_one_of_one_lt₀ hb1).trans hb1
  have hsum_lt : b + b⁻¹ < 2 * b := by linarith
  have hMpos : (0 : ℝ) < (M_val k : ℝ) := by exact_mod_cast M_val_pos k
  have hδ : deltaR k < 2 * Real.sqrt (M_val k : ℝ) := deltaR_lt_two_sqrtM k
  have hlog_b : Real.log b < (1 / 3 : ℝ) * Real.log 2 + (1 / 6 : ℝ) * Real.log (M_val k : ℝ) := by
    have h1 : Real.log b = (1 / 3 : ℝ) * Real.log (deltaR k) :=
      Real.log_rpow (deltaR_pos k) (1 / 3)
    have h2 : Real.log (deltaR k) < Real.log (2 * Real.sqrt (M_val k : ℝ)) :=
      Real.log_lt_log (deltaR_pos k) hδ
    have h3 : Real.log (2 * Real.sqrt (M_val k : ℝ)) =
        Real.log 2 + (1 / 2 : ℝ) * Real.log (M_val k : ℝ) := by
      rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hMpos).ne', Real.log_sqrt hMpos.le]
      ring
    linarith
  have hlog_sum : Real.log (b + b⁻¹) < (4 / 3 : ℝ) * Real.log 2 + (1 / 6 : ℝ) * Real.log (M_val k : ℝ) := by
    have h1 : Real.log (b + b⁻¹) < Real.log (2 * b) :=
      Real.log_lt_log (add_pos (zero_lt_one.trans hb1) (inv_pos.mpr (zero_lt_one.trans hb1))) hsum_lt
    rw [Real.log_mul (by norm_num) (zero_lt_one.trans hb1).ne'] at h1
    linarith
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

theorem hHex_markP_le {k : ℕ} (hk : 1 ≤ k) :
    hHex (markP k) ≤ (1 / 12 : ℝ) * Real.log (M_val k : ℝ) + 2 :=
  (hHex_markP_lt hk).le

/-! ## Section 3 · Six Rational Flags, Local Contacts, Place Data, and Half-Mass Stability -/

/-- An integer unimodular flag `(α, β) ∈ SL₂(ℤ)`. -/
structure UnimodFlag where
  α : Fin 2 → ℤ
  β : Fin 2 → ℤ
  det_eq : α 0 * β 1 - α 1 * β 0 = 1

namespace UnimodFlag

variable (F : UnimodFlag)

def alphaK (K : Type*) [Ring K] : Fin 2 → K := fun j => (F.α j : K)
def betaK (K : Type*) [Ring K] : Fin 2 → K := fun j => (F.β j : K)

def pivot {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  z 0 * (F.β 1 : R) - z 1 * (F.β 0 : R)

def cross {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  (F.α 0 : R) * z 1 - (F.α 1 : R) * z 0

def slope {R : Type*} [Field R] (z : Fin 2 → R) : R :=
  F.cross z / F.pivot z

lemma isCoprime_alpha : IsCoprime (F.α 0) (F.α 1) :=
  ⟨F.β 1, -F.β 0, by linarith [F.det_eq]⟩

lemma det_cast (R : Type*) [CommRing R] :
    (F.α 0 : R) * (F.β 1 : R) - (F.α 1 : R) * (F.β 0 : R) = 1 := by
  have h := congrArg (Int.cast (R := R)) F.det_eq
  simpa using h

lemma coords {R : Type*} [CommRing R] (z : Fin 2 → R) (j : Fin 2) :
    z j = F.pivot z * (F.α j : R) + F.cross z * (F.β j : R) := by
  unfold pivot cross
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · linear_combination -z 0 * F.det_cast R
  · linear_combination -z 1 * F.det_cast R

lemma map_pivot {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.pivot z) = F.pivot (fun j => f (z j)) := by
  simp [pivot]

lemma map_cross {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.cross z) = F.cross (fun j => f (z j)) := by
  simp [cross]

lemma map_slope {R S : Type*} [Field R] [Field S] (f : R →+* S) (z : Fin 2 → R) :
    f (F.slope z) = F.slope (fun j => f (z j)) := by
  rw [slope, map_div₀, map_cross, map_pivot, slope]

lemma max_abv_eq_pivot {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {z : Fin 2 → K} (hp : F.pivot z ≠ 0) (ht : v.abv (F.slope z) ≤ 1) :
    max (v.abv (z 0)) (v.abv (z 1)) = v.abv (F.pivot z) := by
  have hcross_le : v.abv (F.cross z) ≤ v.abv (F.pivot z) := by
    have hmul : F.cross z = F.pivot z * F.slope z := (mul_div_cancel₀ _ hp).symm
    rw [hmul, map_mul]
    exact mul_le_of_le_one_right (v.abv.nonneg _) ht
  apply le_antisymm
  · refine max_le ?_ ?_
    · rw [F.coords z 0]
      refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.α 0 : 𝓞 K))
      · rw [map_mul]; exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.β 0 : 𝓞 K))).trans hcross_le
    · rw [F.coords z 1]
      refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.α 1 : 𝓞 K))
      · rw [map_mul]; exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.β 1 : 𝓞 K))).trans hcross_le
  · unfold pivot
    rw [sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.β 1 : 𝓞 K))).trans
        (le_max_left _ _)
    · rw [v.abv.map_neg, map_mul]
      exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one (F.β 0 : 𝓞 K))).trans
        (le_max_right _ _)

end UnimodFlag

/-- Standard coordinate flags `(1, 0), (0, 1)` and `(0, 1), (-1, 0)`. -/
def coordFlag0 : UnimodFlag := ⟨![1, 0], ![0, 1], by decide⟩
def coordFlag1 : UnimodFlag := ⟨![0, 1], ![-1, 0], by decide⟩

/-- The six primitive rational flags at `p ∣ M` (`oeis-a274721-direct.tex` lines 158–162):
indices `0, 1, 2` are the short class `ω³ = 1` (twice height `h₀ = log(2/√3)`) and
indices `3, 4, 5` are the long class `ω³ = -1` (twice height `h₁ = log(2√3)`). -/
def flagSix : Fin 6 → UnimodFlag
  | ⟨0, _⟩ => ⟨![0, 1], ![-1, 0], by decide⟩
  | ⟨1, _⟩ => ⟨![1, -1], ![0, 1], by decide⟩
  | ⟨2, _⟩ => ⟨![1, 0], ![0, 1], by decide⟩
  | ⟨3, _⟩ => ⟨![2, -1], ![-1, 1], by decide⟩
  | ⟨4, _⟩ => ⟨![1, 1], ![0, 1], by decide⟩
  | ⟨5, _⟩ => ⟨![1, -2], ![0, 1], by decide⟩

lemma hHex_flagSix_short (k : ℕ) {j : Fin 6} (hj : j.val < 3) :
    hHex ((flagSix j).alphaK (E0 k)) = (1 / 2 : ℝ) * TwoBand.Height.h0_const := by
  have hvec : (flagSix j).alphaK (E0 k) = ![((flagSix j).α 0 : E0 k), ((flagSix j).α 1 : E0 k)] := by
    funext i; fin_cases i <;> rfl
  rw [hvec, hHex_primitive_int (flagSix j).isCoprime_alpha]
  fin_cases j <;> simp_all [flagSix, TwoBand.Height.h0_const]

lemma hHex_flagSix_long (k : ℕ) {j : Fin 6} (hj : 3 ≤ j.val) :
    hHex ((flagSix j).alphaK (E0 k)) = (1 / 2 : ℝ) * TwoBand.Height.h1_const := by
  have hvec : (flagSix j).alphaK (E0 k) = ![((flagSix j).α 0 : E0 k), ((flagSix j).α 1 : E0 k)] := by
    funext i; fin_cases i <;> rfl
  rw [hvec, hHex_primitive_int (flagSix j).isCoprime_alpha]
  have h3 : (2 / Real.sqrt 3) * (3 : ℝ) = 2 * Real.sqrt 3 := by
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    field_simp [h3pos.ne']; linarith [h3sq]
  fin_cases j
  · simp at hj
  · simp at hj
  · simp at hj
  · simp only [flagSix, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat, Int.cast_neg,
      Int.cast_one, TwoBand.Height.h1_const]
    have hq : (2 : ℝ) ^ 2 + 2 * -1 + (-1) ^ 2 = 3 := by norm_num
    rw [hq, h3]
  · simp only [flagSix, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
      TwoBand.Height.h1_const]
    have hq : (1 : ℝ) ^ 2 + 1 * 1 + 1 ^ 2 = 3 := by norm_num
    rw [hq, h3]
  · simp only [flagSix, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, TwoBand.Height.h1_const]
    have hq : (1 : ℝ) ^ 2 + 1 * -2 + (-2) ^ 2 = 3 := by norm_num
    rw [hq, h3]

lemma hHex_flagSix_lt_one (k : ℕ) (j : Fin 6) :
    hHex ((flagSix j).alphaK (E0 k)) < 1 := by
  have hlog2sqrt3 : Real.log (2 * Real.sqrt 3) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have h1 : (2 * Real.sqrt 3) ^ 2 < (Real.exp 2) ^ 2 := by
      have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : (2.718 : ℝ) ^ 2 < Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he (by norm_num) two_ne_zero
      have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      rw [hsq]
      nlinarith
    nlinarith [Real.exp_pos 2, show (0 : ℝ) < 2 * Real.sqrt 3 by positivity]
  by_cases hj : j.val < 3
  · rw [hHex_flagSix_short k hj, TwoBand.Height.h0_const]
    have hlt : 2 / Real.sqrt 3 < 2 * Real.sqrt 3 := by
      have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_iff₀ h3pos]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have := Real.log_lt_log (by positivity) hlt
    linarith
  · rw [hHex_flagSix_long k (by omega), TwoBand.Height.h1_const]
    linarith

/-! ### Sixth Roots of Unity `mu6` and Algebraic Contact Formulas for `flagSix` -/

/-- The six 6th roots of unity `1, ζ, ζ², -1, -ζ, -ζ²` in `E0 k`. -/
def mu6 (k : ℕ) : Fin 6 → E0 k
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => zeta0 k
  | ⟨2, _⟩ => zeta0 k ^ 2
  | ⟨3, _⟩ => -1
  | ⟨4, _⟩ => -zeta0 k
  | ⟨5, _⟩ => -(zeta0 k ^ 2)

/-- Unit/3-unit multipliers `c_ω` in `(flagSix j).cross (markP k) = c_ω * (U - ω)`. -/
def crossCoeff6 (k : ℕ) : Fin 6 → E0 k
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => zeta0 k
  | ⟨2, _⟩ => -(zeta0 k ^ 2)
  | ⟨3, _⟩ => zeta0 k - zeta0 k ^ 2
  | ⟨4, _⟩ => 1 - zeta0 k ^ 2
  | ⟨5, _⟩ => zeta0 k - 1

/-- Constant terms `u_ω` in `(flagSix j).pivot (markP k) = u_ω + v_ω * (U - ω)`. -/
def pivotConst6 (k : ℕ) : Fin 6 → E0 k
  | ⟨0, _⟩ => zeta0 k - zeta0 k ^ 2
  | ⟨1, _⟩ => 1 - zeta0 k
  | ⟨2, _⟩ => 1 - zeta0 k ^ 2
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => -(zeta0 k ^ 2)
  | ⟨5, _⟩ => -zeta0 k

/-- Linear coefficients `v_ω` in `(flagSix j).pivot (markP k) = u_ω + v_ω * (U - ω)`. -/
def pivotLin6 (k : ℕ) : Fin 6 → E0 k
  | ⟨0, _⟩ => -(zeta0 k ^ 2)
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => zeta0 k
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => -1

lemma mu6_cube_short (k : ℕ) {j : Fin 6} (hj : j.val < 3) : mu6 k j ^ 3 = 1 := by
  fin_cases j
  · simp [mu6]
  · simp [mu6, zeta0_cube]
  · simp only [mu6]; rw [← pow_mul, mul_comm, pow_mul, zeta0_cube, one_pow]
  · simp at hj
  · simp at hj
  · simp at hj

lemma mu6_cube_long (k : ℕ) {j : Fin 6} (hj : 3 ≤ j.val) : mu6 k j ^ 3 = -1 := by
  fin_cases j
  · simp at hj
  · simp at hj
  · simp at hj
  · simp only [mu6]; norm_num
  · simp only [mu6]; rw [show (-zeta0 k) ^ 3 = -(zeta0 k ^ 3) by ring, zeta0_cube]
  · simp only [mu6]
    have h6 : (zeta0 k ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, zeta0_cube, one_pow]
    linear_combination -h6

lemma mu6_pow_six (k : ℕ) (j : Fin 6) : mu6 k j ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul]
  by_cases hj : j.val < 3
  · rw [mu6_cube_short k hj, one_pow]
  · rw [mu6_cube_long k (by omega)]; norm_num

lemma flagSix_cross_markP (k : ℕ) (j : Fin 6) :
    (flagSix j).cross (markP k) = crossCoeff6 k j * (U0 k - mu6 k j) := by
  have hz2 : zeta0 k ^ 2 = -zeta0 k - 1 := by linear_combination zeta0_sq_add k
  have hz3 : zeta0 k ^ 3 = 1 := zeta0_cube k
  have hz4 : zeta0 k ^ 4 = zeta0 k := by linear_combination zeta0 k * hz3
  fin_cases j <;> simp only [flagSix, UnimodFlag.cross, markP, crossCoeff6, mu6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, Int.cast_neg,
    Int.cast_ofNat] <;>
    (ring_nf; try simp only [hz4, hz3, hz2]; try ring)

lemma flagSix_pivot_markP (k : ℕ) (j : Fin 6) :
    (flagSix j).pivot (markP k) = pivotConst6 k j + pivotLin6 k j * (U0 k - mu6 k j) := by
  have hz2 : zeta0 k ^ 2 = -zeta0 k - 1 := by linear_combination zeta0_sq_add k
  fin_cases j <;> simp only [flagSix, UnimodFlag.pivot, markP, pivotConst6, pivotLin6, mu6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one, Int.cast_neg] <;>
    (ring_nf; try simp only [hz2]; try ring)

lemma crossCoeff6_ne_zero (k : ℕ) (j : Fin 6) : crossCoeff6 k j ≠ 0 := by
  have h1z : 1 - zeta0 k ≠ 0 := sub_ne_zero.mpr (zeta0_ne_one k).symm
  have hz1 : zeta0 k - 1 ≠ 0 := sub_ne_zero.mpr (zeta0_ne_one k)
  have h1z2 : 1 - zeta0 k ^ 2 ≠ 0 := by
    intro h
    have hmul : (1 - zeta0 k) * (1 - zeta0 k ^ 2) = 3 := by
      linear_combination -zeta0_sq_add k + zeta0_cube k
    rw [h, mul_zero] at hmul
    norm_num at hmul
  have hzz2 : zeta0 k - zeta0 k ^ 2 ≠ 0 := by
    intro h
    have hsq : (zeta0 k - zeta0 k ^ 2) ^ 2 = -3 := by
      linear_combination zeta0_sq_add k + (zeta0 k - 2) * zeta0_cube k
    rw [h, zero_pow two_ne_zero] at hsq
    norm_num at hsq
  fin_cases j
  · exact one_ne_zero
  · exact zeta0_ne_zero k
  · exact neg_ne_zero.mpr (pow_ne_zero 2 (zeta0_ne_zero k))
  · exact hzz2
  · exact h1z2
  · exact hz1

/-- No Galois conjugate of `markP k` lies on any of the 6 rational flags (`|σ(U)| ≠ 1`). -/
theorem markP_cross_flagSix_ne_zero {k : ℕ} (hk : 1 ≤ k) (j : Fin 6) (g : E0 k ≃ₐ[ℚ] E0 k) :
    (flagSix j).cross (fun i => g (markP k i)) ≠ 0 := by
  have hmap : (flagSix j).cross (fun i => g (markP k i)) = g ((flagSix j).cross (markP k)) :=
    ((flagSix j).map_cross g.toRingHom (markP k)).symm
  rw [hmap, flagSix_cross_markP, map_mul]
  refine mul_ne_zero ((map_ne_zero_iff g.toRingHom g.injective).mpr (crossCoeff6_ne_zero k j)) ?_
  intro h
  have hUeq : g (U0 k) = g (mu6 k j) := sub_eq_zero.mp (by simpa using h)
  let σ : E0 k →+* ℂ := (E0Subfield k).val.toRingHom.comp g.toRingHom
  have hnorm6 : ‖σ (U0 k)‖ ^ 6 = 1 := by
    have h1 : σ (U0 k) = σ (mu6 k j) := congrArg (E0Subfield k).val hUeq
    rw [← norm_pow, h1, ← map_pow, mu6_pow_six, map_one, norm_one]
  have hnorm1 : ‖σ (U0 k)‖ = 1 := by
    have hle := norm_nonneg (σ (U0 k))
    have hfac : (‖σ (U0 k)‖ - 1) * (‖σ (U0 k)‖ ^ 5 + ‖σ (U0 k)‖ ^ 4 + ‖σ (U0 k)‖ ^ 3 +
        ‖σ (U0 k)‖ ^ 2 + ‖σ (U0 k)‖ + 1) = 0 := by linear_combination hnorm6
    rcases mul_eq_zero.mp hfac with h0 | hpos
    · exact sub_eq_zero.mp h0
    · exfalso
      nlinarith [pow_nonneg hle 5, pow_nonneg hle 4, pow_nonneg hle 3, pow_nonneg hle 2]
  exact norm_embed_U0_ne_one hk σ hnorm1

/-- Factorization `U⁶ - 1 = ∏_{j : Fin 6} (U - mu6 k j)`. -/
lemma U0_six_sub_one_eq_prod (k : ℕ) :
    U0 k ^ 6 - 1 = ∏ j : Fin 6, (U0 k - mu6 k j) := by
  rw [Fin.prod_univ_six]
  simp only [mu6]
  have hz1 := zeta0_sq_add k
  have hz3 := zeta0_cube k
  have hplus : (U0 k - 1) * (U0 k - zeta0 k) * (U0 k - zeta0 k ^ 2) = U0 k ^ 3 - 1 := by
    have hq : (U0 k - zeta0 k) * (U0 k - zeta0 k ^ 2) = U0 k ^ 2 + U0 k + 1 := by
      linear_combination -U0 k * hz1 + hz3
    rw [mul_assoc, hq]; ring
  have hminus : (U0 k - -1) * (U0 k - -zeta0 k) * (U0 k - -(zeta0 k ^ 2)) = U0 k ^ 3 + 1 := by
    have hq : (U0 k - -zeta0 k) * (U0 k - -(zeta0 k ^ 2)) = U0 k ^ 2 - U0 k + 1 := by
      linear_combination U0 k * hz1 + hz3
    rw [mul_assoc, hq]; ring
  calc U0 k ^ 6 - 1 = (U0 k ^ 3 - 1) * (U0 k ^ 3 + 1) := by ring
    _ = ((U0 k - 1) * (U0 k - zeta0 k) * (U0 k - zeta0 k ^ 2)) *
        ((U0 k - -1) * (U0 k - -zeta0 k) * (U0 k - -(zeta0 k ^ 2))) := by rw [hplus, hminus]
    _ = _ := by ring

lemma isIntegral_mu6 (k : ℕ) (j : Fin 6) : IsIntegral ℤ (mu6 k j) := by
  fin_cases j
  · exact isIntegral_one
  · exact isIntegral_zeta0 k
  · exact (isIntegral_zeta0 k).pow 2
  · exact isIntegral_one.neg
  · exact (isIntegral_zeta0 k).neg
  · exact ((isIntegral_zeta0 k).pow 2).neg

lemma abv_natCast_eq_padicVal {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {m : ℕ} (hm : m ≠ 0) :
    v.abv (m : K) = (v.resPrime.val : ℝ) ^ (-(padicValNat v.resPrime.val m : ℤ)) := by
  set p := v.resPrime.val
  have hp : p.Prime := v.resPrime.property
  have : Fact p.Prime := ⟨hp⟩
  have hfac : p ^ padicValNat p m * (m / p ^ padicValNat p m) = m :=
    Nat.mul_div_cancel' (pow_padicValNat_dvd)
  have hndvd : ¬ p ∣ (m / p ^ padicValNat p m) := by
    intro hdvd
    have hpow : p ^ (padicValNat p m + 1) ∣ m := by
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, ?_⟩
      calc m = p ^ padicValNat p m * (m / p ^ padicValNat p m) := hfac.symm
        _ = p ^ padicValNat p m * (p * t) := by rw [ht]
        _ = p ^ (padicValNat p m + 1) * t := by rw [pow_succ]; ring
    have hle := (padicValNat_dvd_iff_le hm).mp hpow
    omega
  have hm0_abv : v.abv ((m / p ^ padicValNat p m : ℕ) : K) = 1 := by
    have hmem : ((m / p ^ padicValNat p m : ℕ) : 𝓞 K) ∉ v.asIdeal := by
      rwa [v.natCast_mem]
    exact (v.abv_eq_one_iff ((m / p ^ padicValNat p m : ℕ) : 𝓞 K)).mpr hmem
  have hp_abv : v.abv (p : K) = (p : ℝ)⁻¹ := v.abv_resPrime
  calc v.abv (m : K) = v.abv (((p ^ padicValNat p m * (m / p ^ padicValNat p m) : ℕ) : K)) := by
        rw [hfac]
    _ = v.abv (p : K) ^ padicValNat p m * v.abv ((m / p ^ padicValNat p m : ℕ) : K) := by
        push_cast; rw [map_mul, map_pow]
    _ = (p : ℝ) ^ (-(padicValNat p m : ℤ)) := by
        rw [hp_abv, hm0_abv, mul_one, zpow_neg, zpow_natCast, inv_pow]

lemma abv_natCast_eq_one_of_not_dvd {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {m : ℕ} (hndvd : ¬ v.resPrime.val ∣ m) : v.abv (m : K) = 1 :=
  (v.abv_eq_one_iff (m : 𝓞 K)).mpr (by rwa [v.natCast_mem])

lemma abv_delta0_eq_one (k : ℕ) (v : FinPlace (E0 k)) : v.abv (delta0 k) = 1 := by
  have h1 : v.abv (delta0 k) ≤ 1 := (FinPlace.isIntegral_iff _).mp (isIntegral_delta0 k) v
  have h2 : v.abv (delta0 k)⁻¹ ≤ 1 := (FinPlace.isIntegral_iff _).mp (isIntegral_delta0_inv k) v
  have hmul : v.abv (delta0 k) * v.abv (delta0 k)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (delta0_ne_zero k), map_one]
  nlinarith [v.abv.nonneg (delta0 k), v.abv.nonneg (delta0 k)⁻¹]

lemma abv_U0_eq_one (k : ℕ) (v : FinPlace (E0 k)) : v.abv (U0 k) = 1 := by
  have h1 : v.abv (U0 k) ≤ 1 := (FinPlace.isIntegral_iff _).mp (isIntegral_U0 k) v
  have h2 : v.abv (U0 k)⁻¹ ≤ 1 := (FinPlace.isIntegral_iff _).mp (isIntegral_U0_inv k) v
  have hmul : v.abv (U0 k) * v.abv (U0 k)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (U0_ne_zero k), map_one]
  nlinarith [v.abv.nonneg (U0 k), v.abv.nonneg (U0 k)⁻¹]

lemma abv_sM0 (k : ℕ) (v : FinPlace (E0 k)) :
    v.abv (sM0 k) = (v.resPrime.val : ℝ) ^ (-((padicValNat v.resPrime.val (M_val k) : ℝ) / 2)) := by
  have hp_pos : (0 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.pos
  have hsq : v.abv (sM0 k) ^ 2 = (v.resPrime.val : ℝ) ^ (-(padicValNat v.resPrime.val (M_val k) : ℤ)) := by
    rw [← map_pow, sM0_sq, abv_natCast_eq_padicVal v (M_val_ne_zero k)]
  have hrpow_sq :
      ((v.resPrime.val : ℝ) ^ (-((padicValNat v.resPrime.val (M_val k) : ℝ) / 2))) ^ 2 =
      (v.resPrime.val : ℝ) ^ (-(padicValNat v.resPrime.val (M_val k) : ℤ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_intCast]
    congr 1; simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat]; ring
  have hnonneg1 : 0 ≤ v.abv (sM0 k) := v.abv.nonneg _
  have hnonneg2 : 0 ≤ (v.resPrime.val : ℝ) ^ (-((padicValNat v.resPrime.val (M_val k) : ℝ) / 2)) :=
    Real.rpow_nonneg hp_pos.le _
  nlinarith

lemma abv_three_unit_of_gt_three {k : ℕ} {v : FinPlace (E0 k)} (hp3 : 3 < v.resPrime.val) :
    v.abv (3 : E0 k) = 1 :=
  abv_natCast_eq_one_of_not_dvd v fun h => by
    have hle : v.resPrime.val ≤ 3 := Nat.le_of_dvd (by decide) h
    omega

lemma abv_two_unit_of_gt_three {k : ℕ} {v : FinPlace (E0 k)} (hp3 : 3 < v.resPrime.val) :
    v.abv (2 : E0 k) = 1 :=
  abv_natCast_eq_one_of_not_dvd v fun h => by
    have hle : v.resPrime.val ≤ 2 := Nat.le_of_dvd (by decide) h
    omega

lemma abv_crossCoeff6_eq_one {k : ℕ} {v : FinPlace (E0 k)} (hp3 : 3 < v.resPrime.val) (j : Fin 6) :
    v.abv (crossCoeff6 k j) = 1 := by
  have hz2 : zeta0 k ^ 2 = -zeta0 k - 1 := by linear_combination zeta0_sq_add k
  have hζ : v.abv (zeta0 k) = 1 := by
    have h3 : v.abv (zeta0 k) ^ 3 = 1 := by rw [← map_pow, zeta0_cube, map_one]
    have hn : 0 ≤ v.abv (zeta0 k) := v.abv.nonneg _
    have hfac : (v.abv (zeta0 k) - 1) * (v.abv (zeta0 k) ^ 2 + v.abv (zeta0 k) + 1) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.mp hfac with h0 | hpos
    · exact sub_eq_zero.mp h0
    · exfalso; nlinarith
  have h3unit : v.abv (3 : E0 k) = 1 := abv_three_unit_of_gt_three hp3
  have h1z_le : v.abv (1 - zeta0 k) ≤ 1 :=
    (FinPlace.isIntegral_iff _).mp (isIntegral_one.sub (isIntegral_zeta0 k)) v
  have h1z2_le : v.abv (1 - zeta0 k ^ 2) ≤ 1 :=
    (FinPlace.isIntegral_iff _).mp (isIntegral_one.sub ((isIntegral_zeta0 k).pow 2)) v
  have hprod1 : (1 - zeta0 k) * (1 - zeta0 k ^ 2) = 3 := by
    linear_combination -zeta0_sq_add k + zeta0_cube k
  have h1z2_eq : v.abv (1 - zeta0 k ^ 2) = 1 := by
    have hm := congrArg v.abv hprod1
    rw [map_mul, h3unit] at hm
    nlinarith [v.abv.nonneg (1 - zeta0 k), v.abv.nonneg (1 - zeta0 k ^ 2)]
  have h1z_eq : v.abv (1 - zeta0 k) = 1 := by
    have hm := congrArg v.abv hprod1
    rw [map_mul, h1z2_eq, mul_one, h3unit] at hm; exact hm
  have hzz2_eq : v.abv (zeta0 k - zeta0 k ^ 2) = 1 := by
    have hfac : zeta0 k - zeta0 k ^ 2 = zeta0 k * (1 - zeta0 k) := by ring
    rw [hfac, map_mul, hζ, h1z_eq, one_mul]
  fin_cases j
  · simp [crossCoeff6]
  · exact hζ
  · change v.abv (-(zeta0 k ^ 2)) = 1
    rw [v.abv.map_neg, map_pow, hζ, one_pow]
  · exact hzz2_eq
  · exact h1z2_eq
  · change v.abv (zeta0 k - 1) = 1
    rw [show zeta0 k - 1 = -(1 - zeta0 k) by ring, v.abv.map_neg, h1z_eq]

lemma abv_pivotConst6_eq_one {k : ℕ} {v : FinPlace (E0 k)} (hp3 : 3 < v.resPrime.val) (j : Fin 6) :
    v.abv (pivotConst6 k j) = 1 := by
  fin_cases j
  · exact abv_crossCoeff6_eq_one hp3 3
  · change v.abv (1 - zeta0 k) = 1
    rw [show 1 - zeta0 k = -(crossCoeff6 k 5) by simp [crossCoeff6],
      v.abv.map_neg, abv_crossCoeff6_eq_one hp3 5]
  · exact abv_crossCoeff6_eq_one hp3 4
  · simp [pivotConst6]
  · exact abv_crossCoeff6_eq_one hp3 2
  · change v.abv (-zeta0 k) = 1
    rw [v.abv.map_neg]
    exact abv_crossCoeff6_eq_one hp3 1

lemma abv_mu6_sub_eq_one {k : ℕ} {v : FinPlace (E0 k)} (hp3 : 3 < v.resPrime.val)
    {j₁ j₂ : Fin 6} (hne : j₁ ≠ j₂) : v.abv (mu6 k j₁ - mu6 k j₂) = 1 := by
  have h2 : v.abv (2 : E0 k) = 1 := abv_two_unit_of_gt_three hp3
  have hζ : v.abv (zeta0 k) = 1 := abv_crossCoeff6_eq_one hp3 1
  have h1z : v.abv (1 - zeta0 k) = 1 := abv_pivotConst6_eq_one hp3 1
  have h1z2 : v.abv (1 - zeta0 k ^ 2) = 1 := abv_pivotConst6_eq_one hp3 2
  have hμ_abv : ∀ j : Fin 6, v.abv (mu6 k j) = 1 := fun j => by
    have h6 : v.abv (mu6 k j) ^ 6 = 1 := by rw [← map_pow, mu6_pow_six, map_one]
    have hn : 0 ≤ v.abv (mu6 k j) := v.abv.nonneg _
    have hfac : (v.abv (mu6 k j) - 1) * (v.abv (mu6 k j) ^ 5 + v.abv (mu6 k j) ^ 4 +
        v.abv (mu6 k j) ^ 3 + v.abv (mu6 k j) ^ 2 + v.abv (mu6 k j) + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.mp hfac with h0 | hpos
    · exact sub_eq_zero.mp h0
    · exfalso
      nlinarith [pow_nonneg hn 5, pow_nonneg hn 4, pow_nonneg hn 3, pow_nonneg hn 2]
  have hμ_ne : mu6 k j₁ ≠ 0 := fun h0 => by
    have := hμ_abv j₁; rw [h0, map_zero] at this; norm_num at this
  have hμ_inj : Function.Injective (mu6 k) := by
    intro a b hab
    by_contra hnab
    have hC : ((mu6 k a : E0 k) : ℂ) = ((mu6 k b : E0 k) : ℂ) := congrArg Subtype.val hab
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hζ2C : zetaC ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
      apply Complex.ext
      · simp [zetaC, sq]; nlinarith
      · simp [zetaC, sq]; ring
    fin_cases a <;> fin_cases b <;> first | exact (hnab rfl).elim | (
      simp only [mu6, coe_zeta0, OneMemClass.coe_one, NegMemClass.coe_neg,
        SubmonoidClass.coe_pow] at hC
      try rw [hζ2C] at hC
      have hre := congrArg Complex.re hC
      have him := congrArg Complex.im hC
      simp only [zetaC, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im] at hre him
      linarith)
  set x : E0 k := mu6 k j₂ / mu6 k j₁
  have hx6 : x ^ 6 = 1 := by
    rw [div_pow, mu6_pow_six, mu6_pow_six, div_one]
  have hx_ne1 : x ≠ 1 := by
    intro h1
    have heq : mu6 k j₂ = mu6 k j₁ := by
      have := (div_eq_one_iff_eq hμ_ne).mp h1; exact this
    exact hne (hμ_inj heq.symm)
  have hx_cases : x = zeta0 k ∨ x = zeta0 k ^ 2 ∨ x = -1 ∨ x = -zeta0 k ∨ x = -(zeta0 k ^ 2) := by
    have hsq : x ^ 3 = 1 ∨ x ^ 3 = -1 := by
      have h : (x ^ 3) ^ 2 = 1 ^ 2 := by rw [← pow_mul, hx6, one_pow]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp h
    rcases hsq with h3 | h3
    · rcases cube_eq_one_cases h3 with hx | hx | hx
      · exact (hx_ne1 hx).elim
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
    · have h3' : (-x) ^ 3 = 1 := by linear_combination -h3
      rcases cube_eq_one_cases h3' with h | h | h
      · exact Or.inr (Or.inr (Or.inl (by linear_combination -h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination -h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination -h))))
  have hfac : mu6 k j₁ - mu6 k j₂ = mu6 k j₁ * (1 - x) := by
    dsimp [x]; field_simp [hμ_ne]
  rw [hfac, map_mul, hμ_abv, one_mul]
  have hz1 := zeta0_sq_add k
  rcases hx_cases with hx | hx | hx | hx | hx
  · rw [hx]; exact h1z
  · rw [hx]; exact h1z2
  · rw [hx, show (1 : E0 k) - -1 = 2 by ring]; exact h2
  · rw [hx, show (1 : E0 k) - -zeta0 k = -(zeta0 k ^ 2) by linear_combination hz1,
      v.abv.map_neg, map_pow, hζ, one_pow]
  · rw [hx, show (1 : E0 k) - -(zeta0 k ^ 2) = -zeta0 k by linear_combination hz1,
      v.abv.map_neg, hζ]

/-- At every place `v ∣ p` with `p > 3` and `p ∣ M`, there is a unique 6th root of unity `mu6 k j`
with `v.abv (U - mu6 k j) < 1`, and it achieves exact valuation `c_p = (1/2) ν_v(M)`. -/
theorem exists_unique_mu6_contact {k : ℕ} {v : FinPlace (E0 k)}
    (hp3 : 3 < v.resPrime.val) (hdiv : v.resPrime.val ∣ M_val k) :
    ∃! j : Fin 6, v.abv (U0 k - mu6 k j) < 1 := by
  have hprod_lt : v.abv (∏ j : Fin 6, (U0 k - mu6 k j)) < 1 := by
    rw [← U0_six_sub_one_eq_prod, U0_six_sub_one, map_mul, map_mul, v.abv.map_neg,
      abv_two_unit_of_gt_three hp3, one_mul, abv_delta0_eq_one, mul_one, abv_sM0]
    have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
    have hpos_val : 0 < padicValNat v.resPrime.val (M_val k) :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_padicValNat_of_dvd (M_val_ne_zero k) hdiv)
    have hp1 : (1 : ℝ) < v.resPrime.val := by exact_mod_cast v.resPrime.property.one_lt
    have hexp_neg : -((padicValNat v.resPrime.val (M_val k) : ℝ) / 2) < 0 := by
      have : (0 : ℝ) < (padicValNat v.resPrime.val (M_val k) : ℝ) := by exact_mod_cast hpos_val
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hexp_neg
  have hex : ∃ j : Fin 6, v.abv (U0 k - mu6 k j) < 1 := by
    by_contra hall
    push Not at hall
    have hge : 1 ≤ ∏ j : Fin 6, v.abv (U0 k - mu6 k j) := by
      rw [Fin.prod_univ_six]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le (hall 0) (hall 1)) (hall 2)) (hall 3)) (hall 4)) (hall 5)
    rw [map_prod] at hprod_lt
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨j₀, hj₀, fun j hj => ?_⟩
  by_contra hne
  have hdiff : mu6 k j - mu6 k j₀ = (U0 k - mu6 k j₀) - (U0 k - mu6 k j) := by ring
  have h1 := abv_mu6_sub_eq_one hp3 hne
  rw [hdiff, sub_eq_add_neg] at h1
  have hlt : v.abv ((U0 k - mu6 k j₀) + -(U0 k - mu6 k j)) < 1 :=
    (v.isNonarchimedean _ _).trans_lt (max_lt hj₀ (by rwa [v.abv.map_neg]))
  linarith

lemma abv_U0_sub_mu6_eq_sM0 {k : ℕ} {v : FinPlace (E0 k)}
    (hp3 : 3 < v.resPrime.val) {j : Fin 6} (hj : v.abv (U0 k - mu6 k j) < 1) :
    v.abv (U0 k - mu6 k j) = v.abv (sM0 k) := by
  have hother : ∀ j' : Fin 6, j' ≠ j → v.abv (U0 k - mu6 k j') = 1 := by
    intro j' hne
    have hle : v.abv (U0 k - mu6 k j') ≤ 1 :=
      (FinPlace.isIntegral_iff _).mp ((isIntegral_U0 k).sub (isIntegral_mu6 k j')) v
    have hge : 1 ≤ v.abv (U0 k - mu6 k j') := by
      have hdiff : mu6 k j - mu6 k j' = (U0 k - mu6 k j') - (U0 k - mu6 k j) := by ring
      have h1 := abv_mu6_sub_eq_one hp3 hne.symm
      rw [hdiff, sub_eq_add_neg] at h1
      have htri := v.isNonarchimedean (U0 k - mu6 k j') (-(U0 k - mu6 k j))
      rw [v.abv.map_neg] at htri
      rw [h1] at htri
      rcases le_max_iff.mp htri with hok | hbad
      · exact hok
      · linarith
    exact le_antisymm hle hge
  have hprod : v.abv (∏ j' : Fin 6, (U0 k - mu6 k j')) = v.abv (U0 k - mu6 k j) := by
    rw [map_prod, Finset.prod_eq_single j (fun j' _ hne => hother j' hne) (by simp)]
  rw [← U0_six_sub_one_eq_prod, U0_six_sub_one, map_mul, map_mul, v.abv.map_neg,
    abv_two_unit_of_gt_three hp3, one_mul, abv_delta0_eq_one, mul_one] at hprod
  exact hprod.symm

lemma flagSix_contact_at_place {k : ℕ} {v : FinPlace (E0 k)}
    (hp3 : 3 < v.resPrime.val) {j : Fin 6} (hj : v.abv (U0 k - mu6 k j) < 1) :
    v.abv ((flagSix j).pivot (markP k)) = 1 ∧
    v.abv ((flagSix j).cross (markP k)) = v.abv (sM0 k) ∧
    v.abv ((flagSix j).slope (markP k)) = v.abv (sM0 k) := by
  have hU := abv_U0_sub_mu6_eq_sM0 hp3 hj
  have hcross : v.abv ((flagSix j).cross (markP k)) = v.abv (sM0 k) := by
    rw [flagSix_cross_markP, map_mul, abv_crossCoeff6_eq_one hp3 j, one_mul, hU]
  have hpivot : v.abv ((flagSix j).pivot (markP k)) = 1 := by
    rw [flagSix_pivot_markP]
    have hconst : v.abv (pivotConst6 k j) = 1 := abv_pivotConst6_eq_one hp3 j
    have hlin_le : v.abv (pivotLin6 k j) ≤ 1 := by
      have hint : IsIntegral ℤ (pivotLin6 k j) := by
        fin_cases j
        · exact ((isIntegral_zeta0 k).pow 2).neg
        · exact isIntegral_one.neg
        · exact isIntegral_one.neg
        · exact isIntegral_zeta0 k
        · exact isIntegral_one.neg
        · exact isIntegral_one.neg
      exact (FinPlace.isIntegral_iff _).mp hint v
    have hlt : v.abv (pivotLin6 k j * (U0 k - mu6 k j)) < 1 := by
      rw [map_mul]
      calc v.abv (pivotLin6 k j) * v.abv (U0 k - mu6 k j)
          ≤ 1 * v.abv (U0 k - mu6 k j) := mul_le_mul_of_nonneg_right hlin_le (v.abv.nonneg _)
        _ < 1 := by simpa using hj
    apply le_antisymm
    · exact (v.isNonarchimedean _ _).trans (max_le hconst.le hlt.le)
    · have hback : pivotConst6 k j = (pivotConst6 k j + pivotLin6 k j * (U0 k - mu6 k j)) -
          pivotLin6 k j * (U0 k - mu6 k j) := by ring
      have htri := v.isNonarchimedean (pivotConst6 k j + pivotLin6 k j * (U0 k - mu6 k j))
        (-(pivotLin6 k j * (U0 k - mu6 k j)))
      rw [← sub_eq_add_neg, ← hback, hconst, v.abv.map_neg] at htri
      rcases le_max_iff.mp htri with hok | hbad
      · exact hok
      · linarith
  refine ⟨hpivot, hcross, ?_⟩
  rw [UnimodFlag.slope, map_div₀, hcross, hpivot, div_one]

/-- Class characterization at `v ∣ p` (`p > 3, p ∣ M`):
`j.val < 3 ↔ v.abv (i₀ + k) < 1` and `3 ≤ j.val ↔ v.abv (i₀ - k) < 1`. -/
lemma mu6_class_iff_i0_add_k {k : ℕ} {v : FinPlace (E0 k)}
    (hp3 : 3 < v.resPrime.val) (_hdiv : v.resPrime.val ∣ M_val k)
    {j : Fin 6} (hj : v.abv (U0 k - mu6 k j) < 1) :
    (j.val < 3 ↔ v.abv (i0 k + (k : E0 k)) < 1) ∧
    (3 ≤ j.val ↔ v.abv (i0 k - (k : E0 k)) < 1) := by
  have hsM_lt : v.abv (sM0 k) < 1 := by
    rw [← abv_U0_sub_mu6_eq_sM0 hp3 hj]; exact hj
  have hU3_lt : v.abv (U0 k ^ 3 - mu6 k j ^ 3) < 1 := by
    have hfac : U0 k ^ 3 - mu6 k j ^ 3 = (U0 k - mu6 k j) *
        (U0 k ^ 2 + U0 k * mu6 k j + mu6 k j ^ 2) := by ring
    have hint : IsIntegral ℤ (U0 k ^ 2 + U0 k * mu6 k j + mu6 k j ^ 2) :=
      (((isIntegral_U0 k).pow 2).add ((isIntegral_U0 k).mul (isIntegral_mu6 k j))).add
        ((isIntegral_mu6 k j).pow 2)
    rw [hfac, map_mul]
    calc v.abv (U0 k - mu6 k j) * v.abv (U0 k ^ 2 + U0 k * mu6 k j + mu6 k j ^ 2)
        ≤ v.abv (U0 k - mu6 k j) * 1 :=
          mul_le_mul_of_nonneg_left ((FinPlace.isIntegral_iff _).mp hint v) (v.abv.nonneg _)
      _ < 1 := by simpa using hj
  have hi_abv : v.abv (i0 k) = 1 := by
    have hsq : v.abv (i0 k) ^ 2 = 1 := by rw [← map_pow, i0_sq, v.abv.map_neg, map_one]
    nlinarith [v.abv.nonneg (i0 k)]
  have hnot_both : ¬ (v.abv (i0 k + (k : E0 k)) < 1 ∧ v.abv (i0 k - (k : E0 k)) < 1) := by
    rintro ⟨h1, h2⟩
    have hsum : (i0 k + (k : E0 k)) + (i0 k - (k : E0 k)) = 2 * i0 k := by ring
    have hlt := (v.isNonarchimedean (i0 k + (k : E0 k)) (i0 k - (k : E0 k))).trans_lt (max_lt h1 h2)
    rw [hsum, map_mul, abv_two_unit_of_gt_three hp3, hi_abv, one_mul] at hlt
    exact lt_irrefl 1 hlt
  have hik_lt : v.abv (i0 k * (k : E0 k) - mu6 k j ^ 3) < 1 := by
    have heq : i0 k * (k : E0 k) - mu6 k j ^ 3 = (U0 k ^ 3 - mu6 k j ^ 3) - i0 k * sM0 k := by
      rw [U0_cube, delta0]; ring
    rw [heq, sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans_lt (max_lt hU3_lt ?_)
    rw [v.abv.map_neg, map_mul, hi_abv, one_mul]; exact hsM_lt
  have hshort_imp : j.val < 3 → v.abv (i0 k + (k : E0 k)) < 1 := fun hlt => by
    rw [mu6_cube_short k hlt] at hik_lt
    have hmul : i0 k * (i0 k + (k : E0 k)) = i0 k * (k : E0 k) - 1 := by
      linear_combination i0_sq k
    have h := congrArg v.abv hmul
    rw [map_mul, hi_abv, one_mul] at h
    rwa [h]
  have hlong_imp : 3 ≤ j.val → v.abv (i0 k - (k : E0 k)) < 1 := fun hge => by
    rw [mu6_cube_long k hge] at hik_lt
    have hmul : -i0 k * (i0 k - (k : E0 k)) = i0 k * (k : E0 k) - -1 := by
      linear_combination -i0_sq k
    have h := congrArg v.abv hmul
    rw [map_mul, v.abv.map_neg, hi_abv, one_mul] at h
    rwa [h]
  constructor
  · refine ⟨hshort_imp, fun hadd => ?_⟩
    by_contra hnot
    exact hnot_both ⟨hadd, hlong_imp (by omega)⟩
  · refine ⟨hlong_imp, fun hsub => ?_⟩
    by_contra hnot
    exact hnot_both ⟨hshort_imp (by omega), hsub⟩

/-! ### Total Weight Above `p` and Equal `1/2` Weight of the Two `ℚ(i)`-Classes -/

/-- Total normalized local degree above any prime `p` equals `1`. -/
theorem sum_weight_pPlaces {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    ∑ v ∈ pPlaces K p, v.place.weight = 1 := by
  let p' : Nat.Primes := ⟨p, Fact.out⟩
  have hexp := Emb.expect_place (K := K) (some p') (fun _ => (1 : ℝ))
  have hlhs : (𝔼 _σ : K →+* closureAt (some p'), (1 : ℝ)) = 1 :=
    Finset.expect_const (Finset.univ_nonempty (α := K →+* closureAt (some p'))) 1
  rw [hlhs] at hexp
  have hsupp : Function.HasFiniteSupport
      (fun v : Place K => if v.base = some p' then v.weight * 1 else 0) := by
    have hfin : Set.Finite (Place.fin '' ((pPlaces K p : Finset (FinPlace K)) : Set (FinPlace K))) :=
      (pPlaces K p).finite_toSet.image Place.fin
    refine hfin.subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    cases v with
    | inf u => simp at hv
    | fin u =>
      have hbase : u.resPrime = p' := by
        by_contra hne
        exact hv (by simp [hne])
      exact ⟨u, by simp [mem_pPlaces, hbase, p'], rfl⟩
  rw [Place.finsum_split hsupp] at hexp
  have hinf0 : (∑ w : InfinitePlace K,
      if (Place.inf w).base = some p' then (Place.inf w).weight * 1 else 0) = 0 := by simp
  rw [hinf0, zero_add] at hexp
  have hfin_eq : (∑ᶠ v : FinPlace K, if (Place.fin v).base = some p' then (Place.fin v).weight * 1 else 0) =
      ∑ v ∈ pPlaces K p, v.place.weight := by
    rw [finsum_eq_sum_of_support_subset _ (s := pPlaces K p)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hres : v.resPrime = p' := Subtype.ext (mem_pPlaces.mp hv)
      simp [hres]
    · intro v hv
      simp only [Function.mem_support, ne_eq] at hv
      have hres : v.resPrime = p' := by
        by_contra hne
        exact hv (by simp [hne])
      simp [mem_pPlaces, hres, p']
  linarith

/-- Comapping a finite place by a Galois automorphism preserves its normalized weight. -/
lemma weight_comap_aut {K : Type*} [Field K] [NumberField K]
    (g : K ≃ₐ[ℚ] K) (v : FinPlace K) :
    (v.comap g.toRingHom).place.weight = v.place.weight := by
  have hdeg : v.place.deg = (v.place.comap g.toRingHom).deg * v.place.relDeg g.toRingHom :=
    Place.deg_eq (i := g.toRingHom) rfl
  rw [Place.relDeg_equiv g.toRingEquiv, mul_one, Place.comap_fin] at hdeg
  change ((v.comap g.toRingHom).place.deg : ℝ) / (Module.finrank ℚ K : ℝ) =
    (v.place.deg : ℝ) / (Module.finrank ℚ K : ℝ)
  rw [← hdeg]

/-- At every prime `p > 3` dividing `M_val k`, the short (`ω³ = 1`) and long (`ω³ = -1`)
`ℚ(i)`-classes each carry total normalized degree `1/2` (`oeis-a274721-direct.tex` line 164). -/
theorem sum_weight_classes_eq_half {k p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hdiv : p ∣ M_val k) :
    (∑ v ∈ (pPlaces (E0 k) p).filter (fun v => v.abv (i0 k + (k : E0 k)) < 1), v.place.weight) = 1 / 2 ∧
    (∑ v ∈ (pPlaces (E0 k) p).filter (fun v => v.abv (i0 k - (k : E0 k)) < 1), v.place.weight) = 1 / 2 := by
  let Splus := (pPlaces (E0 k) p).filter (fun v => v.abv (i0 k + (k : E0 k)) < 1)
  let Sminus := (pPlaces (E0 k) p).filter (fun v => v.abv (i0 k - (k : E0 k)) < 1)
  have hdisj : Disjoint Splus Sminus := by
    rw [Finset.disjoint_filter]
    intro v hv h1 h2
    have hv3 : 3 < v.resPrime.val := by rw [mem_pPlaces.mp hv]; exact hp3
    have hsum : (i0 k + (k : E0 k)) + (i0 k - (k : E0 k)) = 2 * i0 k := by ring
    have hi_abv : v.abv (i0 k) = 1 := by
      have hsq : v.abv (i0 k) ^ 2 = 1 := by rw [← map_pow, i0_sq, v.abv.map_neg, map_one]
      nlinarith [v.abv.nonneg (i0 k)]
    have hlt := (v.isNonarchimedean _ _).trans_lt (max_lt h1 h2)
    rw [hsum, map_mul, abv_two_unit_of_gt_three hv3, hi_abv, one_mul] at hlt
    exact lt_irrefl 1 hlt
  have hunion : Splus ∪ Sminus = pPlaces (E0 k) p := by
    ext v
    simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
      have hmul : (i0 k + (k : E0 k)) * (i0 k - (k : E0 k)) = -(M_val k : E0 k) := by
        unfold M_val; push_cast; linear_combination i0_sq k
      have hprod_lt : v.abv (i0 k + (k : E0 k)) * v.abv (i0 k - (k : E0 k)) < 1 := by
        rw [← map_mul, hmul, v.abv.map_neg, abv_natCast_eq_padicVal v (M_val_ne_zero k), hvp]
        have hpos : 0 < padicValNat p (M_val k) :=
          Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_padicValNat_of_dvd (M_val_ne_zero k) hdiv)
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        rw [zpow_neg, zpow_natCast]
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 hpos.ne')
      by_cases h1 : v.abv (i0 k + (k : E0 k)) < 1
      · exact Or.inl ⟨hv, h1⟩
      · push Not at h1
        refine Or.inr ⟨hv, ?_⟩
        by_contra h2; push Not at h2
        have := one_le_mul_of_one_le_of_one_le h1 h2
        linarith
  have hsum_eq1 : (∑ v ∈ Splus, v.place.weight) + (∑ v ∈ Sminus, v.place.weight) = 1 := by
    rw [← Finset.sum_union hdisj, hunion, sum_weight_pPlaces]
  -- Complex conjugation `conjAut k` bijects `Splus` with `Sminus` preserving weights!
  have htau_eq : (∑ v ∈ Splus, v.place.weight) = ∑ v ∈ Sminus, v.place.weight := by
    let τ := conjAut k
    have habv_comap : ∀ (v : FinPlace (E0 k)) (x : E0 k),
        (v.comap τ.toRingHom).abv x = v.abv (τ x) := fun v x =>
      Place.abv_comap τ.toRingHom v.place x
    have hcomap_invol : ∀ v : FinPlace (E0 k),
        (v.comap τ.toRingHom).comap τ.toRingHom = v := fun v => by
      apply Place.fin_injective
      apply Place.ext
      intro x
      change ((v.comap τ.toRingHom).comap τ.toRingHom).abv x = v.abv x
      rw [habv_comap, habv_comap]
      change v.abv ((τ * τ) x) = v.abv x
      rw [conjAut_invol]; rfl
    refine Finset.sum_nbij (fun v => v.comap τ.toRingHom) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Splus, Sminus, Finset.mem_filter, mem_pPlaces] at hv ⊢
      refine ⟨by simpa using hv.1, ?_⟩
      rw [habv_comap, map_sub, conjAut_i0, map_natCast,
        show -i0 k - (k : E0 k) = -(i0 k + (k : E0 k)) by ring, v.abv.map_neg]
      exact hv.2
    · intro v₁ _ v₂ _ heq
      have h := congrArg (fun u : FinPlace (E0 k) => u.comap τ.toRingHom) heq
      rwa [hcomap_invol, hcomap_invol] at h
    · intro w hw
      refine ⟨w.comap τ.toRingHom, ?_, hcomap_invol w⟩
      simp only [Finset.mem_coe, Splus, Sminus, Finset.mem_filter, mem_pPlaces] at hw ⊢
      refine ⟨by simpa using hw.1, ?_⟩
      rw [habv_comap, map_add, conjAut_i0, map_natCast,
        show -i0 k + (k : E0 k) = -(i0 k - (k : E0 k)) by ring, w.abv.map_neg]
      exact hw.2
    · intro v _
      exact (weight_comap_aut τ v).symm
  exact ⟨by linarith, by linarith⟩

/-! ### Complete Local Assignment (`placeFlag`, `placeWeight`, `placeC`, `placeD`) -/

/-- Chosen 6th-root index at a place `v ∣ p` with `p > 3` and `p ∣ M_val k`. -/
def placeMuIdx {k : ℕ} {v : FinPlace (E0 k)}
    (hp3 : 3 < v.resPrime.val) (hdiv : v.resPrime.val ∣ M_val k) : Fin 6 :=
  (exists_unique_mu6_contact hp3 hdiv).choose

lemma placeMuIdx_spec {k : ℕ} {v : FinPlace (E0 k)}
    (hp3 : 3 < v.resPrime.val) (hdiv : v.resPrime.val ∣ M_val k) :
    v.abv (U0 k - mu6 k (placeMuIdx hp3 hdiv)) < 1 :=
  (exists_unique_mu6_contact hp3 hdiv).choose_spec.1

/-- Complete unimodular flag assignment at every finite place `v : FinPlace (E0 k)`. -/
def placeFlag (k : ℕ) (v : FinPlace (E0 k)) : UnimodFlag :=
  if h : 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k then
    flagSix (placeMuIdx h.1 h.2)
  else if v.abv (markP k 1) ≤ v.abv (markP k 0) then
    coordFlag0
  else
    coordFlag1

/-- Local contact lower bound `c_v` (`(1/2) ν_v(M)` at `p > 3, p ∣ M`; `0` elsewhere). -/
def placeC (k : ℕ) (v : FinPlace (E0 k)) : ℝ :=
  if 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k then
    ((padicValNat v.resPrime.val (M_val k) : ℝ) / 2) * Real.log v.resPrime.val
  else
    0

/-- Local weight `w_v` (`oeis-a274721-direct.tex` lines 158–164). -/
def placeWeight (k : ℕ) (v : FinPlace (E0 k)) : ℝ :=
  if 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k then
    let c := ((padicValNat v.resPrime.val (M_val k) : ℝ) / 2) * Real.log v.resPrime.val
    if v.resPrime.val = 17 then
      if v.abv (i0 k + (k : E0 k)) < 1 then c else (3 / 4 : ℝ) * c
    else
      if v.abv (i0 k + (k : E0 k)) < 1 then (3 / 2 : ℝ) * c else 0
  else
    0

/-- Local first-order derivative lower bound `d_v` (`oeis-a274721-direct.tex` Section 5). -/
def placeD (k : ℕ) (v : FinPlace (E0 k)) : ℝ :=
  if 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k then
    let c := ((padicValNat v.resPrime.val (M_val k) : ℝ) / 2) * Real.log v.resPrime.val
    if v.resPrime.val = 17 then c - Real.log 17 else -c
  else if v.resPrime.val = 2 ∨ v.resPrime.val = 3 then
    -((3 / 2 : ℝ) * Real.log v.resPrime.val)
  else
    0

lemma placeC_nonneg (k : ℕ) (v : FinPlace (E0 k)) : 0 ≤ placeC k v := by
  unfold placeC
  split_ifs
  · have hlog : 0 ≤ Real.log v.resPrime.val :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
    positivity
  · exact le_rfl

lemma placeWeight_nonneg (k : ℕ) (v : FinPlace (E0 k)) : 0 ≤ placeWeight k v := by
  unfold placeWeight
  split_ifs
  all_goals
    have hlog : 0 ≤ Real.log v.resPrime.val :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
    positivity

lemma placeWeight_le_three_halves_placeC (k : ℕ) (v : FinPlace (E0 k)) :
    placeWeight k v ≤ (3 / 2 : ℝ) * placeC k v := by
  unfold placeWeight placeC
  have hc : 0 ≤ ((padicValNat v.resPrime.val (M_val k) : ℝ) / 2) * Real.log v.resPrime.val := by
    have hlog : 0 ≤ Real.log v.resPrime.val :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
    positivity
  split_ifs <;> linarith

lemma placeD_le_placeC (k : ℕ) (v : FinPlace (E0 k)) : placeD k v ≤ placeC k v := by
  unfold placeD placeC
  have hlog : 0 ≤ Real.log v.resPrime.val :=
    Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
  have hlog17 : 0 ≤ Real.log (17 : ℝ) := Real.log_nonneg (by norm_num)
  have hc : 0 ≤ ((padicValNat v.resPrime.val (M_val k) : ℝ) / 2) * Real.log v.resPrime.val := by
    positivity
  split_ifs <;> linarith

/-- At every finite place `v`, the chosen unimodular flag has nonzero pivot and integral slope,
and `placeC k v ≤ -log (v.abv (slope))` (with equality at `p > 3, p ∣ M`). -/
theorem placeSlope_integral_and_contact (k : ℕ) (v : FinPlace (E0 k)) :
    (placeFlag k v).pivot (markP k) ≠ 0 ∧
    v.abv ((placeFlag k v).slope (markP k)) ≤ 1 ∧
    ((placeFlag k v).slope (markP k) = 0 ∨
      placeC k v ≤ -Real.log (v.abv ((placeFlag k v).slope (markP k)))) := by
  unfold placeFlag placeC
  by_cases h : 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k
  · rw [dite_eq_left h, ite_eq_left h]
    have hspec := placeMuIdx_spec h.1 h.2
    obtain ⟨hpiv, _, hslope⟩ := flagSix_contact_at_place h.1 hspec
    have hpiv_ne : (flagSix (placeMuIdx h.1 h.2)).pivot (markP k) ≠ 0 :=
      fun h0 => by rw [h0, map_zero] at hpiv; norm_num at hpiv
    have hslope_le : v.abv ((flagSix (placeMuIdx h.1 h.2)).slope (markP k)) ≤ 1 := by
      rw [hslope, ← abv_U0_sub_mu6_eq_sM0 h.1 hspec]; exact hspec.le
    refine ⟨hpiv_ne, hslope_le, Or.inr ?_⟩
    rw [hslope, abv_sM0, Real.log_rpow (by exact_mod_cast v.resPrime.property.pos)]
    linarith
  · rw [dite_eq_right h, ite_eq_right h]
    have hmax_pos : 0 < max (v.abv (markP k 0)) (v.abv (markP k 1)) :=
      max_abv_pos_of_ne_zero v (markP_ne_zero k)
    by_cases hle : v.abv (markP k 1) ≤ v.abv (markP k 0)
    · rw [ite_eq_left hle]
      have h0pos : 0 < v.abv (markP k 0) := by rwa [max_eq_left hle] at hmax_pos
      have h0ne : markP k 0 ≠ 0 := fun h0 => by rw [h0, map_zero] at h0pos; exact lt_irrefl 0 h0pos
      have hpiv : coordFlag0.pivot (markP k) = markP k 0 := by simp [coordFlag0, UnimodFlag.pivot]
      have hcross : coordFlag0.cross (markP k) = markP k 1 := by simp [coordFlag0, UnimodFlag.cross]
      have hsl : v.abv (coordFlag0.slope (markP k)) ≤ 1 := by
        rw [UnimodFlag.slope, hcross, hpiv, map_div₀, div_le_one h0pos]; exact hle
      refine ⟨hpiv ▸ h0ne, hsl, ?_⟩
      by_cases hs0 : coordFlag0.slope (markP k) = 0
      · exact Or.inl hs0
      · exact Or.inr (neg_nonneg.mpr (Real.log_nonpos (v.abv.pos hs0).le hsl))
    · rw [ite_eq_right hle]
      have hlt : v.abv (markP k 0) < v.abv (markP k 1) := not_le.mp hle
      have h1pos : 0 < v.abv (markP k 1) := by rwa [max_eq_right hlt.le] at hmax_pos
      have h1ne : markP k 1 ≠ 0 := fun h1 => by rw [h1, map_zero] at h1pos; exact lt_irrefl 0 h1pos
      have hpiv : coordFlag1.pivot (markP k) = markP k 1 := by simp [coordFlag1, UnimodFlag.pivot]
      have hcross : coordFlag1.cross (markP k) = -markP k 0 := by simp [coordFlag1, UnimodFlag.cross]
      have hsl : v.abv (coordFlag1.slope (markP k)) ≤ 1 := by
        rw [UnimodFlag.slope, hcross, hpiv, map_div₀, v.abv.map_neg, div_le_one h1pos]; exact hlt.le
      refine ⟨hpiv ▸ h1ne, hsl, ?_⟩
      by_cases hs0 : coordFlag1.slope (markP k) = 0
      · exact Or.inl hs0
      · exact Or.inr (neg_nonneg.mpr (Real.log_nonpos (v.abv.pos hs0).le hsl))

/-! ### Contact-Height Inequality and Half-Mass Stability (`7/32 < 7/16`) -/

/-- Local projective contact `log max_j |X_j|_v + log max_j |Y_j|_v - log |det(X, Y)|_v`. -/
def localContact {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) (X Y : Fin 2 → K) : ℝ :=
  Real.log (max (v.abv (X 0)) (v.abv (X 1))) +
  Real.log (max (v.abv (Y 0)) (v.abv (Y 1))) -
  Real.log (v.abv (X 0 * Y 1 - X 1 * Y 0))

lemma localContact_nonneg {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) {X Y : Fin 2 → K} (hdet : X 0 * Y 1 - X 1 * Y 0 ≠ 0) :
    0 ≤ localContact v X Y := by
  have hX : X ≠ 0 := fun h => hdet (by simp [h])
  have hY : Y ≠ 0 := fun h => hdet (by simp [h])
  have hmX := max_abv_pos_of_ne_zero v hX
  have hmY := max_abv_pos_of_ne_zero v hY
  have hd_pos : 0 < v.abv (X 0 * Y 1 - X 1 * Y 0) := v.abv.pos hdet
  have hle : v.abv (X 0 * Y 1 - X 1 * Y 0) ≤
      max (v.abv (X 0)) (v.abv (X 1)) * max (v.abv (Y 0)) (v.abv (Y 1)) := by
    rw [sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (v.abv.nonneg _) hmX.le
    · rw [v.abv.map_neg, map_mul]
      exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (v.abv.nonneg _) hmX.le
  unfold localContact
  have hlog := Real.log_le_log hd_pos hle
  rw [Real.log_mul hmX.ne' hmY.ne'] at hlog
  linarith

/-- Product-formula contact-height bound (`oeis-a274721-direct.tex` line 166):
for any two non-proportional vectors `X, Y ∈ K²`,
`∑_{v fin} n_v * localContact v X Y ≤ hHex X + hHex Y`. -/
theorem sum_localContact_le_hHex_add {K : Type*} [Field K] [NumberField K]
    {X Y : Fin 2 → K} (hdet : X 0 * Y 1 - X 1 * Y 0 ≠ 0) :
    (∑ᶠ v : FinPlace K, v.place.weight * localContact v X Y) ≤ hHex X + hHex Y := by
  have hX : X ≠ 0 := fun h => hdet (by simp [h])
  have hY : Y ≠ 0 := fun h => hdet (by simp [h])
  set D : K := X 0 * Y 1 - X 1 * Y 0
  have hsuppX := hasFiniteSupport_fin_log_max hX
  have hsuppY := hasFiniteSupport_fin_log_max hY
  have hsuppD : Function.HasFiniteSupport (fun v : FinPlace K => v.place.weight * Real.log (v.abv D)) := by
    refine ((Place.hasFiniteMulSupport hdet).preimage Place.fin_injective.injOn).subset fun v hv => ?_
    simp only [Function.mem_support, ne_eq] at hv
    intro h1
    change v.abv D = 1 at h1
    exact hv (by rw [h1, Real.log_one, mul_zero])
  have hsplit : (∑ᶠ v : FinPlace K, v.place.weight * localContact v X Y) =
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1)))) +
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (max (v.abv (Y 0)) (v.abv (Y 1)))) -
      (∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv D)) := by
    have h1 : ∀ v : FinPlace K,
        v.place.weight * localContact v X Y =
          (v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1))) +
           v.place.weight * Real.log (max (v.abv (Y 0)) (v.abv (Y 1)))) -
          v.place.weight * Real.log (v.abv D) := fun v => by unfold localContact; ring
    simp_rw [h1]
    have hsuppXY : Function.HasFiniteSupport
        (fun v : FinPlace K =>
          v.place.weight * Real.log (max (v.abv (X 0)) (v.abv (X 1))) +
          v.place.weight * Real.log (max (v.abv (Y 0)) (v.abv (Y 1)))) :=
      hsuppX.add hsuppY
    rw [finsum_sub_distrib hsuppXY hsuppD, finsum_add_distrib hsuppX hsuppY]
  have hprod :
      (𝔼 σ : K →+* ℂ, Real.log ‖σ D‖) +
        ∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv D) = 0 := by
    have hinf_eq : (𝔼 σ : K →+* ℂ, Real.log ‖σ D‖) =
        ∑ᶠ v : Place K, if v.base = none then v.weight * Real.log (v.abv D) else 0 := by
      have h := Emb.expect_place (K := K) none (fun v => Real.log (v.abv D))
      rw [← h]; rfl
    have hsupp_all : Function.HasFiniteSupport (fun v : Place K => v.weight * Real.log (v.abv D)) := by
      refine (Place.hasFiniteMulSupport hdet).subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq] at hv
      intro h1; change v.abv D = 1 at h1; exact hv (by rw [h1, Real.log_one, mul_zero])
    have hfin_eq : (∑ᶠ v : FinPlace K, v.place.weight * Real.log (v.abv D)) =
        ∑ᶠ v : Place K, if v.base ≠ none then v.weight * Real.log (v.abv D) else 0 := by
      have hsub_supp : Function.HasFiniteSupport
          (fun v : Place K => if v.base ≠ none then v.weight * Real.log (v.abv D) else 0) :=
        hsupp_all.subset fun v hv => by
          simp only [Function.mem_support, ne_eq] at hv ⊢
          intro h0; exact hv (by simp [h0])
      rw [Place.finsum_split hsub_supp]
      have hinf0 : (∑ w : InfinitePlace K,
          if (Place.inf w).base ≠ none then (Place.inf w).weight * Real.log ((Place.inf w).abv D) else 0) = 0 := by
        simp
      rw [hinf0, zero_add]
      refine finsum_congr fun v => ?_; simp
    have hsupp1 : Function.HasFiniteSupport
        (fun v : Place K => if v.base = none then v.weight * Real.log (v.abv D) else 0) :=
      hsupp_all.subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢; intro h0; exact hv (by simp [h0])
    have hsupp2 : Function.HasFiniteSupport
        (fun v : Place K => if v.base ≠ none then v.weight * Real.log (v.abv D) else 0) :=
      hsupp_all.subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢; intro h0; exact hv (by simp [h0])
    rw [hinf_eq, hfin_eq, ← finsum_add_distrib hsupp1 hsupp2]
    calc _ = ∑ᶠ v : Place K, v.weight * Real.log (v.abv D) := by
            refine finsum_congr fun v => ?_; by_cases h : v.base = none <;> simp [h]
      _ = 0 := Place.product_formula D
  have harch_le : (𝔼 σ : K →+* ℂ, Real.log ‖σ D‖) ≤
      (𝔼 σ : K →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (X j)))) +
      (𝔼 σ : K →+* ℂ, (1 / 2 : ℝ) * Real.log (hexNormSq (fun j => σ (Y j)))) := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun σ _ => ?_
    have hD_pos : 0 < ‖σ D‖ := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hdet)
    have hX_pos : 0 < hexNormSq (fun j => σ (X j)) := hexNormSq_pos fun h0 =>
      hX (funext fun j => σ.injective ((congrFun h0 j).trans (map_zero σ).symm))
    have hY_pos : 0 < hexNormSq (fun j => σ (Y j)) := hexNormSq_pos fun h0 =>
      hY (funext fun j => σ.injective ((congrFun h0 j).trans (map_zero σ).symm))
    have hhad := norm_det_le_hexNorm (fun j => σ (X j)) (fun j => σ (Y j))
    have hD_eq : σ D = σ (X 0) * σ (Y 1) - σ (X 1) * σ (Y 0) := by
      simp [D]
    rw [← hD_eq] at hhad
    have hlog := Real.log_le_log hD_pos hhad
    rw [Real.log_mul (Real.sqrt_pos.mpr hX_pos).ne' (Real.sqrt_pos.mpr hY_pos).ne',
      Real.log_sqrt hX_pos.le, Real.log_sqrt hY_pos.le] at hlog
    linarith
  rw [hsplit]
  unfold hHex
  linarith

lemma localContact_unimodFlag {K : Type*} [Field K] [NumberField K]
    (v : FinPlace K) (F : UnimodFlag) {X : Fin 2 → K}
    (hp : F.pivot X ≠ 0) (hc : F.cross X ≠ 0) (ht : v.abv (F.slope X) ≤ 1) :
    localContact v X (F.alphaK K) = -Real.log (v.abv (F.slope X)) := by
  unfold localContact
  have hmaxX := F.max_abv_eq_pivot v hp ht
  have hmaxA : max (v.abv (F.alphaK K 0)) (v.abv (F.alphaK K 1)) = 1 := by
    apply le_antisymm
    · exact max_le (v.abv_le_one (F.α 0 : 𝓞 K)) (v.abv_le_one (F.α 1 : 𝓞 K))
    · obtain ⟨u, w, huw⟩ := F.isCoprime_alpha
      have huwK : (u : K) * (F.α 0 : K) + (w : K) * (F.α 1 : K) = 1 := by exact_mod_cast huw
      have h1 : (1 : ℝ) = v.abv ((u : K) * (F.α 0 : K) + (w : K) * (F.α 1 : K)) := by
        rw [huwK, map_one]
      rw [h1]
      refine (v.isNonarchimedean _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one (u : 𝓞 K))).trans
          (le_max_left _ _)
      · rw [map_mul]
        exact (mul_le_of_le_one_left (v.abv.nonneg _) (v.abv_le_one (w : 𝓞 K))).trans
          (le_max_right _ _)
  have hdet_eq : X 0 * F.alphaK K 1 - X 1 * F.alphaK K 0 = -F.cross X := by
    unfold UnimodFlag.alphaK UnimodFlag.cross; ring
  rw [hmaxX, hmaxA, Real.log_one, add_zero, hdet_eq, v.abv.map_neg, UnimodFlag.slope, map_div₀,
    Real.log_div (v.abv.pos hc).ne' (v.abv.pos hp).ne']
  ring

/-! ### Elementary Arithmetic Bounds (`22 H < 25 T`, `T > 12000`, `ord₂ M ≤ 1`, `ord₃ M = 0`) -/

lemma M_val_lt_pow25 {n k : ℕ} (hn : 2 ≤ n) (hk : k < 5 ^ n) : M_val k < 25 ^ n := by
  unfold M_val
  rw [show (25 : ℕ) = 5 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm 2, pow_mul]
  have hh : 1 < (5 : ℕ) ^ n := one_lt_pow₀ (by decide) (by omega)
  nlinarith [Nat.mul_self_le_mul_self (show k + 1 ≤ 5 ^ n by omega)]

lemma padicValNat_2_M_le_one (k : ℕ) : padicValNat 2 (M_val k) ≤ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra! h
  have h4 : 2 ^ 2 ∣ M_val k := (padicValNat_dvd_iff_le (M_val_ne_zero k)).mpr h
  unfold M_val at h4
  have hmod : (k ^ 2 + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hsq : (k ^ 2 + 1) % 4 = ((k % 4) ^ 2 + 1) % 4 := by
    rw [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod]
  rw [hsq] at hmod
  rcases hr with h | h | h | h <;> rw [h] at hmod <;> norm_num at hmod

lemma padicValNat_3_M_eq_zero (k : ℕ) : padicValNat 3 (M_val k) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply padicValNat.eq_zero_of_not_dvd
  intro h3
  unfold M_val at h3
  have hmod : (k ^ 2 + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hsq : (k ^ 2 + 1) % 3 = ((k % 3) ^ 2 + 1) % 3 := by
    rw [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod]
  rw [hsq] at hmod
  rcases hr with h | h | h <;> rw [h] at hmod <;> norm_num at hmod

lemma log_17_gt_two : (2 : ℝ) < Real.log 17 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 17)]
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  rw [h2]; nlinarith [Real.exp_pos 1]

lemma padicValNat_17_ge {n k : ℕ} (h17 : 17 ^ n ∣ M_val k) :
    n ≤ padicValNat 17 (M_val k) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact (padicValNat_dvd_iff_le (M_val_ne_zero k)).mp h17

theorem T_gt_12000 {n k : ℕ} (hn : 6000 ≤ n) (h17 : 17 ^ n ∣ M_val k) :
    (12000 : ℝ) < (padicValNat 17 (M_val k) : ℝ) * Real.log 17 := by
  have hm : (6000 : ℝ) ≤ (padicValNat 17 (M_val k) : ℝ) := by
    exact_mod_cast hn.trans (padicValNat_17_ge h17)
  nlinarith [log_17_gt_two]

theorem ratio_22H_lt_25T {n k : ℕ} (hn : 6000 ≤ n) (hk : k < 5 ^ n) (h17 : 17 ^ n ∣ M_val k) :
    22 * Real.log (M_val k : ℝ) < 25 * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) := by
  have hMlt : (M_val k : ℝ) < (25 : ℝ) ^ n := by
    exact_mod_cast M_val_lt_pow25 (by omega) hk
  have hlogM : Real.log (M_val k : ℝ) < (n : ℝ) * Real.log 25 := by
    calc Real.log (M_val k : ℝ)
        < Real.log ((25 : ℝ) ^ n) := Real.log_lt_log (by exact_mod_cast M_val_pos k) hMlt
      _ = (n : ℝ) * Real.log 25 := Real.log_pow 25 n
  have hratio : 22 * Real.log 25 < 25 * Real.log 17 := by
    have hpow : ((25 : ℝ) ^ 22) < (17 : ℝ) ^ 25 := by exact_mod_cast size_ratio
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    exact hlog
  have hm : (n : ℝ) ≤ (padicValNat 17 (M_val k) : ℝ) := by
    exact_mod_cast padicValNat_17_ge h17
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog17 : 0 < Real.log 17 := by linarith [log_17_gt_two]
  calc 22 * Real.log (M_val k : ℝ)
      < 22 * ((n : ℝ) * Real.log 25) := by nlinarith
    _ = (n : ℝ) * (22 * Real.log 25) := by ring
    _ < (n : ℝ) * (25 * Real.log 17) := mul_lt_mul_of_pos_left hratio hn_pos
    _ ≤ (padicValNat 17 (M_val k) : ℝ) * (25 * Real.log 17) := by nlinarith
    _ = 25 * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) := by ring

/-! ### Total Mass at 17 and Half-Mass Stability -/

lemma hasFiniteSupport_placeWeight (k : ℕ) :
    Function.HasFiniteSupport (fun v : FinPlace (E0 k) => v.place.weight * placeWeight k v) := by
  let S : Finset (FinPlace (E0 k)) := (M_val k).primeFactors.biUnion fun p => pPlaces (E0 k) p
  refine S.finite_toSet.subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq] at hv
  have hw : placeWeight k v ≠ 0 := fun h0 => hv (by rw [h0, mul_zero])
  have hcond : 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k := by
    by_contra hnot; exact hw (by unfold placeWeight; rw [ite_eq_right hnot])
  simp only [Finset.mem_coe, S, Finset.mem_biUnion, Nat.mem_primeFactors, mem_pPlaces]
  exact ⟨v.resPrime.val, ⟨v.resPrime.property, hcond.2, M_val_ne_zero k⟩, rfl⟩

/-- Total flag mass at `p = 17` equals `(7 / 16) * T`. -/
theorem total_weight_at_17 {n k : ℕ} (hn : 1 ≤ n) (h17 : 17 ^ n ∣ M_val k) :
    ∑ v ∈ pPlaces (E0 k) 17, v.place.weight * placeWeight k v =
      (7 / 16 : ℝ) * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hdvd17 : 17 ∣ M_val k := (dvd_pow_self 17 (by omega)).trans h17
  obtain ⟨hplus, hminus⟩ := sum_weight_classes_eq_half (k := k) (p := 17) (by decide) hdvd17
  set c17 : ℝ := ((padicValNat 17 (M_val k) : ℝ) / 2) * Real.log 17
  have hval : ∀ v ∈ pPlaces (E0 k) 17,
      v.place.weight * placeWeight k v =
        (if v.abv (i0 k + (k : E0 k)) < 1 then v.place.weight * c17 else 0) +
        (if v.abv (i0 k - (k : E0 k)) < 1 then v.place.weight * ((3 / 4 : ℝ) * c17) else 0) := by
    intro v hv
    have hv17 : v.resPrime.val = 17 := mem_pPlaces.mp hv
    have hcond : 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k := ⟨by omega, hv17 ▸ hdvd17⟩
    have hspec := placeMuIdx_spec hcond.1 hcond.2
    obtain ⟨hshort, hlong⟩ := mu6_class_iff_i0_add_k hcond.1 hcond.2 hspec
    unfold placeWeight
    rw [ite_eq_left hcond, ite_eq_left hv17]
    have hc_eq : ((padicValNat v.resPrime.val (M_val k) : ℝ) / 2) * Real.log v.resPrime.val = c17 := by
      simp [hv17, c17]
    rw [hc_eq]
    by_cases h1 : v.abv (i0 k + (k : E0 k)) < 1
    · have hj : (placeMuIdx hcond.1 hcond.2).val < 3 := hshort.mpr h1
      have h2 : ¬ v.abv (i0 k - (k : E0 k)) < 1 := fun hm => absurd (hlong.mpr hm) (by omega)
      simp [h1, h2]
    · have hj : 3 ≤ (placeMuIdx hcond.1 hcond.2).val := by
        by_contra hlt; exact h1 (hshort.mp (by omega))
      have h2 : v.abv (i0 k - (k : E0 k)) < 1 := hlong.mp hj
      simp [h1, h2]
  rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_mul, ← Finset.sum_mul, hplus, hminus]
  dsimp [c17]; ring

theorem total_flag_mass_ge {n k : ℕ} (hn : 1 ≤ n) (h17 : 17 ^ n ∣ M_val k) :
    (7 / 16 : ℝ) * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) ≤
      ∑ᶠ v : FinPlace (E0 k), v.place.weight * placeWeight k v := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [← total_weight_at_17 hn h17]
  let S := (hasFiniteSupport_placeWeight k).toFinset ∪ pPlaces (E0 k) 17
  rw [finsum_eq_sum_of_support_subset _ (s := S) (fun v hv =>
    Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hv))]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right) fun v _ _ =>
    mul_nonneg v.place.weight_pos.le (placeWeight_nonneg k v)

/-- Half-mass stability (`oeis-a274721-direct.tex` lines 166–168):
for EVERY nonzero vector `z ∈ (E0 k)²`, the total flag mass on `[z]` plus the entire mark mass
`R = 91/36` is strictly below `(7 / 32) * T ≤ (1/2) * (total flag mass)`. -/
theorem half_mass_stability {n k : ℕ} (hn : 6000 ≤ n) (hk1 : 1 ≤ k) (hk5 : k < 5 ^ n)
    (h17 : 17 ^ n ∣ M_val k) (z : Fin 2 → E0 k) (hz : z ≠ 0) :
    (∑ᶠ v : FinPlace (E0 k), if (placeFlag k v).cross z = 0 then v.place.weight * placeWeight k v else 0) +
      (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) <
    (7 / 32 : ℝ) * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) := by
  set T : ℝ := (padicValNat 17 (M_val k) : ℝ) * Real.log 17
  set H : ℝ := Real.log (M_val k : ℝ)
  have hT : (12000 : ℝ) < T := T_gt_12000 hn h17
  have h22 : 22 * H < 25 * T := ratio_22H_lt_25T hn hk5 h17
  have hR : TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2) = 91 / 36 :=
    TwoBand.Height.R_total_val
  rw [hR]
  by_cases hex : ∃ j : Fin 6, (flagSix j).cross z = 0
  · obtain ⟨j₀, hj₀⟩ := hex
    -- `z` is proportional to `(flagSix j₀).alphaK (E0 k)`, so any place `v` with `placeWeight k v > 0`
    -- and `(placeFlag k v).cross z = 0` has `placeFlag k v = flagSix j₀` (hence contact `placeC k v`).
    have hz_prop : ∃ lam : E0 k, lam ≠ 0 ∧ z = lam • (flagSix j₀).alphaK (E0 k) := by
      refine ⟨(flagSix j₀).pivot z, ?_, ?_⟩
      · intro hp0
        apply hz
        funext i
        rw [(flagSix j₀).coords z i, hp0, hj₀, zero_mul, zero_mul, add_zero]
        rfl
      · funext i
        rw [(flagSix j₀).coords z i, hj₀, zero_mul, add_zero]
        rfl
    obtain ⟨lam, hlam_ne, hzeq⟩ := hz_prop
    have hdet_ne : markP k 0 * (flagSix j₀).alphaK (E0 k) 1 -
        markP k 1 * (flagSix j₀).alphaK (E0 k) 0 ≠ 0 := by
      have hrew : markP k 0 * (flagSix j₀).alphaK (E0 k) 1 -
          markP k 1 * (flagSix j₀).alphaK (E0 k) 0 = -((flagSix j₀).cross (markP k)) := by
        unfold UnimodFlag.alphaK UnimodFlag.cross; ring
      rw [hrew, neg_ne_zero]
      exact markP_cross_flagSix_ne_zero hk1 j₀ 1
    -- Bound each term by `(3/2) * v.place.weight * localContact v (markP k) ((flagSix j₀).alphaK (E0 k))`!
    have hterm_le : ∀ v : FinPlace (E0 k),
        (if (placeFlag k v).cross z = 0 then v.place.weight * placeWeight k v else 0) ≤
        (3 / 2 : ℝ) * (v.place.weight * localContact v (markP k) ((flagSix j₀).alphaK (E0 k))) := by
      intro v
      have hlc_nn : 0 ≤ localContact v (markP k) ((flagSix j₀).alphaK (E0 k)) :=
        localContact_nonneg v hdet_ne
      by_cases hcz : (placeFlag k v).cross z = 0
      · rw [ite_eq_left hcz]
        by_cases hcond : 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k
        · have hfl : placeFlag k v = flagSix (placeMuIdx hcond.1 hcond.2) := by
            unfold placeFlag; rw [dite_eq_left hcond]
          -- Show `placeMuIdx hcond.1 hcond.2 = j₀` because the 6 flags are pairwise non-proportional!
          have hcross_eq0 : (flagSix (placeMuIdx hcond.1 hcond.2)).cross
              ((flagSix j₀).alphaK (E0 k)) = 0 := by
            rw [hfl, hzeq] at hcz
            have hsmul : (flagSix (placeMuIdx hcond.1 hcond.2)).cross
                (lam • (flagSix j₀).alphaK (E0 k)) =
                lam * (flagSix (placeMuIdx hcond.1 hcond.2)).cross ((flagSix j₀).alphaK (E0 k)) := by
              unfold UnimodFlag.cross; simp; ring
            rw [hsmul] at hcz
            exact (mul_eq_zero.mp hcz).resolve_left hlam_ne
          have hidx_eq : placeMuIdx hcond.1 hcond.2 = j₀ := by
            by_contra hne
            have hint_det : ((flagSix (placeMuIdx hcond.1 hcond.2)).α 0 * (flagSix j₀).α 1 -
                (flagSix (placeMuIdx hcond.1 hcond.2)).α 1 * (flagSix j₀).α 0 : ℤ) ≠ 0 := by
              generalize placeMuIdx hcond.1 hcond.2 = j₁ at hne ⊢
              fin_cases j₁ <;> fin_cases j₀ <;> first | exact (hne rfl).elim | decide
            have hcast : ((flagSix (placeMuIdx hcond.1 hcond.2)).α 0 * (flagSix j₀).α 1 -
                (flagSix (placeMuIdx hcond.1 hcond.2)).α 1 * (flagSix j₀).α 0 : ℤ) = (0 : E0 k) := by
              simpa [UnimodFlag.cross, UnimodFlag.alphaK] using hcross_eq0
            exact hint_det (Int.cast_eq_zero.mp hcast)
          have hw_le : placeWeight k v ≤ (3 / 2 : ℝ) * placeC k v :=
            placeWeight_le_three_halves_placeC k v
          obtain ⟨hpiv_ne, hsl_le, hcl⟩ := placeSlope_integral_and_contact k v
          have hcross_ne : (placeFlag k v).cross (markP k) ≠ 0 := by
            rw [hfl, hidx_eq]; exact markP_cross_flagSix_ne_zero hk1 j₀ 1
          have hsl_ne : (placeFlag k v).slope (markP k) ≠ 0 := div_ne_zero hcross_ne hpiv_ne
          have hc_le_val : placeC k v ≤ -Real.log (v.abv ((placeFlag k v).slope (markP k))) :=
            hcl.resolve_left hsl_ne
          have hlc_eq : localContact v (markP k) ((flagSix j₀).alphaK (E0 k)) =
              -Real.log (v.abv ((placeFlag k v).slope (markP k))) := by
            rw [← hidx_eq, ← hfl]
            exact localContact_unimodFlag v (placeFlag k v) hpiv_ne hcross_ne hsl_le
          rw [hlc_eq]
          have hwv : 0 ≤ v.place.weight := v.place.weight_pos.le
          nlinarith
        · have hw0 : placeWeight k v = 0 := by unfold placeWeight; rw [ite_eq_right hcond]
          rw [hw0, mul_zero]
          exact mul_nonneg (by norm_num) (mul_nonneg v.place.weight_pos.le hlc_nn)
      · rw [ite_eq_right hcz]
        exact mul_nonneg (by norm_num) (mul_nonneg v.place.weight_pos.le hlc_nn)
    have hsupp_lhs : Function.HasFiniteSupport
        (fun v : FinPlace (E0 k) => if (placeFlag k v).cross z = 0 then v.place.weight * placeWeight k v else 0) :=
      (hasFiniteSupport_placeWeight k).subset fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv ⊢
        intro h0; exact hv (by simp [h0])
    have hsupp_rhs : Function.HasFiniteSupport
        (fun v : FinPlace (E0 k) => v.place.weight * localContact v (markP k) ((flagSix j₀).alphaK (E0 k))) := by
      have hX := hasFiniteSupport_fin_log_max (markP_ne_zero k)
      have hA_ne : (flagSix j₀).alphaK (E0 k) ≠ 0 := fun h => hdet_ne (by simp [h])
      have hA := hasFiniteSupport_fin_log_max hA_ne
      have hD : Function.HasFiniteSupport (fun v : FinPlace (E0 k) =>
          v.place.weight * Real.log (v.abv (markP k 0 * (flagSix j₀).alphaK (E0 k) 1 -
            markP k 1 * (flagSix j₀).alphaK (E0 k) 0))) := by
        refine ((Place.hasFiniteMulSupport hdet_ne).preimage Place.fin_injective.injOn).subset fun v hv => ?_
        simp only [Function.mem_support, ne_eq] at hv
        intro h1; change v.abv _ = 1 at h1; exact hv (by rw [h1, Real.log_one, mul_zero])
      refine ((hX.union hA).union hD).subset fun v hv => ?_
      simp only [Function.mem_support, ne_eq] at hv
      by_contra hnot
      simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hnot
      exact hv (by unfold localContact; linarith [hnot.1.1, hnot.1.2, hnot.2])
    have hsum_le :
        (∑ᶠ v : FinPlace (E0 k), if (placeFlag k v).cross z = 0 then v.place.weight * placeWeight k v else 0) ≤
        (3 / 2 : ℝ) * (hHex (markP k) + hHex ((flagSix j₀).alphaK (E0 k))) := by
      have hsupp_rhs3 : Function.HasFiniteSupport
          (fun v : FinPlace (E0 k) =>
            (3 / 2 : ℝ) * (v.place.weight * localContact v (markP k) ((flagSix j₀).alphaK (E0 k)))) :=
        hsupp_rhs.subset fun v hv => by
          simp only [Function.mem_support, ne_eq] at hv ⊢
          intro h0; exact hv (by rw [h0, mul_zero])
      have h1 : (∑ᶠ v : FinPlace (E0 k),
            if (placeFlag k v).cross z = 0 then v.place.weight * placeWeight k v else 0) ≤
          ∑ᶠ v : FinPlace (E0 k),
            (3 / 2 : ℝ) * (v.place.weight * localContact v (markP k) ((flagSix j₀).alphaK (E0 k))) :=
        finsum_le_finsum hsupp_lhs hsupp_rhs3 hterm_le
      rw [← mul_finsum] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (sum_localContact_le_hHex_add hdet_ne) (by norm_num))
    have hP := hHex_markP_lt hk1
    have hF := hHex_flagSix_lt_one k j₀
    linarith
  · -- `z` is NOT proportional to any of the 6 flags, so every place with `placeWeight > 0` gives 0!
    push Not at hex
    have hzero : ∀ v : FinPlace (E0 k),
        (if (placeFlag k v).cross z = 0 then v.place.weight * placeWeight k v else 0) = 0 := by
      intro v
      by_cases hcond : 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k
      · have hfl : placeFlag k v = flagSix (placeMuIdx hcond.1 hcond.2) := by
          unfold placeFlag; rw [dite_eq_left hcond]
        rw [hfl, ite_eq_right (hex (placeMuIdx hcond.1 hcond.2))]
      · have hw0 : placeWeight k v = 0 := by unfold placeWeight; rw [ite_eq_right hcond]
        simp [hw0]
    rw [finsum_eq_zero_of_forall_eq_zero hzero, zero_add]
    linarith

/-! ## Section 4 · Explicit Error Bounds (`C_p^0`, `2(C_P + D_P) < 18`) and Local Derivative Bounds -/

/-! ### 4.1. Elementary Logarithm Bounds and Cost Allowances -/

lemma log_two_lt : Real.log 2 < 3 / 4 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (2.718 : ℝ) ^ 3 < Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  have h16 : (2 : ℝ) ^ 4 < Real.exp 3 := by linarith [show (2 : ℝ) ^ 4 < (2.718 : ℝ) ^ 3 by norm_num]
  have hlog := Real.log_lt_log (by positivity) h16
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog; linarith

lemma log_three_lt : Real.log 3 < 6 / 5 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he6 : (2.718 : ℝ) ^ 6 < Real.exp 6 := by
    rw [show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  have h243 : (3 : ℝ) ^ 5 < Real.exp 6 := by linarith [show (3 : ℝ) ^ 5 < (2.718 : ℝ) ^ 6 by norm_num]
  have hlog := Real.log_lt_log (by positivity) h243
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog; linarith

lemma log_six_lt_two : Real.log 6 < 2 := by
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt, log_three_lt]

lemma log_seventeen_lt_three : Real.log 17 < 3 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (2.718 : ℝ) ^ 3 < Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [show (17 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]

lemma log_135_div_16_lt_three : Real.log (135 / 16 : ℝ) < 3 := by
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (2.718 : ℝ) ^ 3 < Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (by norm_num) (by decide)
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [show (135 / 16 : ℝ) < (2.718 : ℝ) ^ 3 by norm_num]

theorem cost_17_lt_eight : 4 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) * Real.log 17 < 8 := by
  rw [TwoBand.Height.R_J_val]; linarith [log_seventeen_lt_three]

theorem cost_17_lt_sixteen : 4 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) * Real.log 17 < 16 := by
  linarith [cost_17_lt_eight]

theorem cost_small_primes_lt_eight :
    6 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) * Real.log 6 < 8 := by
  rw [TwoBand.Height.R_J_val]; linarith [log_six_lt_two]

theorem height_const_lt_24 :
    8 * (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) < 24 := by
  rw [TwoBand.Height.R_total_val]; norm_num

/-! ### 4.2. Profile `a = 1_I + 1_J` and Explicit `C_p^0` Sum Bound -/

/-- The A274721 two-band profile `a = 1_{[2/5, 9/5)} + 1_{[4/5, 3/2)}`. -/
def aProfile (z : ℝ) : ℝ :=
  Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z +
  Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z

lemma aProfile_nonneg (z : ℝ) : 0 ≤ aProfile z := by
  unfold aProfile
  exact add_nonneg
    (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
    (Set.indicator_nonneg (fun _ _ => zero_le_one) z)

lemma aProfile_le_two (z : ℝ) : aProfile z ≤ 2 := by
  unfold aProfile
  have h1 : Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z ≤ 1 := by
    by_cases h : z ∈ Set.Ico (2 / 5 : ℝ) (9 / 5) <;> simp [h]
  have h2 : Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z ≤ 1 := by
    by_cases h : z ∈ Set.Ico (4 / 5 : ℝ) (3 / 2) <;> simp [h]
  linarith

lemma aProfile_eq_zero_of_not_mem_I {z : ℝ} (hz : z ∉ Set.Ico (2 / 5 : ℝ) (9 / 5)) :
    aProfile z = 0 := by
  have hzJ : z ∉ Set.Ico (4 / 5 : ℝ) (3 / 2) := fun h =>
    hz ⟨by linarith [h.1], by linarith [h.2]⟩
  simp [aProfile, hz, hzJ]

lemma aProfile_mul_shift_le {q : ℝ} (hq : 1 ≤ q) (z : ℝ) :
    aProfile z * aProfile (z / q) ≤
      Set.indicator (Set.Ico ((2 / 5 : ℝ) * q) (9 / 5)) (fun _ => (4 : ℝ)) z := by
  have hq_pos : 0 < q := by linarith
  by_cases hz : z ∈ Set.Ico ((2 / 5 : ℝ) * q) (9 / 5)
  · rw [Set.indicator_of_mem hz]
    have h1 := aProfile_nonneg z
    have h2 := aProfile_nonneg (z / q)
    have h3 := aProfile_le_two z
    have h4 := aProfile_le_two (z / q)
    nlinarith
  · rw [Set.indicator_of_notMem hz]
    have hzero : aProfile z * aProfile (z / q) = 0 := by
      simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at hz
      rcases hz with hlt | hge
      · have hzq : z / q < 2 / 5 := (div_lt_iff₀ hq_pos).mpr hlt
        rw [aProfile_eq_zero_of_not_mem_I (fun h => absurd h.1 (not_le.mpr hzq)), mul_zero]
      · rw [aProfile_eq_zero_of_not_mem_I (fun h => absurd h.2 (not_lt.mpr hge)), zero_mul]
    rw [hzero]

lemma aProfile_mul_shift_eq_zero {q : ℝ} (hq : (9 / 2 : ℝ) ≤ q) (z : ℝ) :
    aProfile z * aProfile (z / q) = 0 := by
  have h1 := aProfile_mul_shift_le (by linarith : (1 : ℝ) ≤ q) z
  have hnn : 0 ≤ aProfile z * aProfile (z / q) := mul_nonneg (aProfile_nonneg z) (aProfile_nonneg _)
  have hempty : z ∉ Set.Ico ((2 / 5 : ℝ) * q) (9 / 5) := fun h => by linarith [h.1, h.2]
  rw [Set.indicator_of_notMem hempty] at h1
  linarith

/-- Explicit `C_p^0(a)` matching `TwoBand.Height.scalar_integral_eq_Cp0`. -/
def Cp0_a (p : Nat.Primes) (N : ℕ) : ℝ :=
  Real.log p.val * ∑ k ∈ Finset.Icc 1 (2 * N),
    ∫ z in ((p.val : ℝ) ^ (-(N : ℤ)))..((p.val : ℝ) ^ ((N : ℤ) + 1)),
      aProfile z * aProfile (z / (p.val : ℝ) ^ k) / z ^ 2

private lemma intervalIntegrable_indicator_div_sq {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z ^ 2)
      MeasureTheory.volume a b := by
  have hcont : ContinuousOn (fun z : ℝ => (1 : ℝ) / z ^ 2) (Set.uIcc a b) := by
    refine continuousOn_const.div (continuousOn_pow 2) fun z hz => ?_
    rw [Set.uIcc_of_le hab] at hz
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
  have hint : IntervalIntegrable (fun z : ℝ => (1 : ℝ) / z ^ 2) MeasureTheory.volume a b :=
    hcont.intervalIntegrable
  have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z ^ 2) =
      Set.indicator (Set.Ico c d) (fun z : ℝ => (1 : ℝ) / z ^ 2) := by
    funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
  rw [heq]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint ⊢
  exact hint.indicator measurableSet_Ico

private lemma intervalIntegrable_aProfile_mul_shift {a b q : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hq : 0 < q) :
    IntervalIntegrable (fun z : ℝ => aProfile z * aProfile (z / q) / z ^ 2)
      MeasureTheory.volume a b := by
  have hind : ∀ c₁ d₁ c₂ d₂ : ℝ,
      IntervalIntegrable (fun z : ℝ =>
        Set.indicator (Set.Ico c₁ d₁) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico c₂ d₂) (fun _ => (1 : ℝ)) (z / q) / z ^ 2)
        MeasureTheory.volume a b := fun c₁ d₁ c₂ d₂ => by
    have heq : (fun z : ℝ =>
        Set.indicator (Set.Ico c₁ d₁) (fun _ => (1 : ℝ)) z *
        Set.indicator (Set.Ico c₂ d₂) (fun _ => (1 : ℝ)) (z / q) / z ^ 2) =
      fun z : ℝ => Set.indicator (Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)))
        (fun _ => (1 : ℝ)) z / z ^ 2 := by
      funext z
      have hiff : z / q ∈ Set.Ico c₂ d₂ ↔ z ∈ Set.Ico (c₂ * q) (d₂ * q) := by
        simp only [Set.mem_Ico, le_div_iff₀ hq, div_lt_iff₀ hq]
      by_cases h1 : z ∈ Set.Ico c₁ d₁ <;> by_cases h2 : z / q ∈ Set.Ico c₂ d₂
      · have h2' := hiff.mp h2
        have h3 : z ∈ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) :=
          ⟨max_le h1.1 h2'.1, lt_min h1.2 h2'.2⟩
        simp [h1, h2, h3]
      · have h3 : z ∉ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) := fun h =>
          h2 (hiff.mpr ⟨(le_max_right _ _).trans h.1, h.2.trans_le (min_le_right _ _)⟩)
        simp [h1, h2, h3]
      · have h3 : z ∉ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) := fun h =>
          h1 ⟨(le_max_left _ _).trans h.1, h.2.trans_le (min_le_left _ _)⟩
        simp [h1, h2, h3]
      · have h3 : z ∉ Set.Ico (max c₁ (c₂ * q)) (min d₁ (d₂ * q)) := fun h =>
          h1 ⟨(le_max_left _ _).trans h.1, h.2.trans_le (min_le_left _ _)⟩
        simp [h1, h2, h3]
    rw [heq]
    exact intervalIntegrable_indicator_div_sq ha hab
  have hsum : (fun z : ℝ => aProfile z * aProfile (z / q) / z ^ 2) =
      fun z : ℝ =>
        (Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) (z / q) / z ^ 2 +
         Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) (z / q) / z ^ 2) +
        (Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) (z / q) / z ^ 2 +
         Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z *
         Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) (z / q) / z ^ 2) := by
    funext z; unfold aProfile; ring
  rw [hsum]
  exact ((hind _ _ _ _).add (hind _ _ _ _)).add ((hind _ _ _ _).add (hind _ _ _ _))

private lemma integral_indicator_Ico_div_sq {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ z in a..b, Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2) =
      4 * TwoBand.Height.intervalMass c d := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2) =
      Set.indicator (Set.Ico c d) (fun z : ℝ => (4 : ℝ) / z ^ 2) := by
    funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
  rw [heq, intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.setIntegral_indicator measurableSet_Ico]
  have hIoo : (∫ z in Set.Ioo a b ∩ Set.Ico c d, (4 : ℝ) / z ^ 2) =
      ∫ z in Set.Ioo c d, (4 : ℝ) / z ^ 2 := by
    rcases eq_or_lt_of_le hac with rfl | hac'
    · have hinter : Set.Ioo a b ∩ Set.Ico a d = Set.Ioo a d := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
        exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hdb⟩, ⟨h.1.le, h.2⟩⟩⟩
      rw [hinter]
    · have hinter : Set.Ioo a b ∩ Set.Ico c d = Set.Ico c d := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
        exact ⟨fun h => h.2, fun h => ⟨⟨hac'.trans_le h.1, h.2.trans_le hdb⟩, h⟩⟩
      rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioo]
  rw [hIoo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcd]
  have hrew : (fun z : ℝ => (4 : ℝ) / z ^ 2) = fun z : ℝ => (4 : ℝ) * (1 / z ^ 2) := by
    funext z; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  rfl

private lemma intervalIntegrable_indicator4_div_sq {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable
      (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2)
      MeasureTheory.volume a b := by
  have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (4 : ℝ)) z / z ^ 2) =
      fun z : ℝ => (4 : ℝ) * (Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z ^ 2) := by
    funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]; ring
  rw [heq]
  exact (intervalIntegrable_indicator_div_sq ha hab).const_mul 4

theorem Cp0_a_eq_zero_of_ge_five {p : Nat.Primes} (hp : 5 ≤ p.val) (N : ℕ) :
    Cp0_a p N = 0 := by
  unfold Cp0_a
  have hsum0 : (∑ k ∈ Finset.Icc 1 (2 * N),
      ∫ z in ((p.val : ℝ) ^ (-(N : ℤ)))..((p.val : ℝ) ^ ((N : ℤ) + 1)),
        aProfile z * aProfile (z / (p.val : ℝ) ^ k) / z ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hq : (9 / 2 : ℝ) ≤ (p.val : ℝ) ^ k := by
      have hp5 : (5 : ℝ) ≤ p.val := by exact_mod_cast hp
      have h1 : (5 : ℝ) ^ 1 ≤ (p.val : ℝ) ^ k :=
        (pow_le_pow_left₀ (by norm_num) hp5 1).trans
          (pow_le_pow_right₀ (by linarith) hk1)
      linarith [pow_one (5 : ℝ)]
    have hzero : ∀ z : ℝ, aProfile z * aProfile (z / (p.val : ℝ) ^ k) / z ^ 2 = 0 := fun z => by
      rw [aProfile_mul_shift_eq_zero hq z, zero_div]
    simp_rw [hzero]
    exact intervalIntegral.integral_zero
  rw [hsum0, mul_zero]

theorem Cp0_a_two_le {N : ℕ} (hN : 2 ≤ N) :
    Cp0_a ⟨2, Nat.prime_two⟩ N ≤ 4 * (25 / 36 + 5 / 72) * Real.log 2 := by
  unfold Cp0_a
  set a : ℝ := (2 : ℝ) ^ (-(N : ℤ))
  set b : ℝ := (2 : ℝ) ^ ((N : ℤ) + 1)
  have ha_pos : 0 < a := zpow_pos (by norm_num) _
  have ha_le : a ≤ 4 / 5 := by
    have h1 : a ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega : -(N : ℤ) ≤ -(2 : ℤ))
    have h2 : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
    rw [h2] at h1; linarith
  have hb_ge : (9 / 5 : ℝ) ≤ b := by
    have h1 : (2 : ℝ) ^ (3 : ℤ) ≤ b :=
      zpow_le_zpow_right₀ (by norm_num) (by omega : (3 : ℤ) ≤ (N : ℤ) + 1)
    have h2 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
    rw [h2] at h1; linarith
  have hab : a ≤ b := ha_le.trans (by linarith)
  have hterm : ∀ k ∈ Finset.Icc 1 (2 * N),
      (∫ z in a..b, aProfile z * aProfile (z / (2 : ℝ) ^ k) / z ^ 2) ≤
        (if k = 1 then (4 * (25 / 36) : ℝ) else 0) +
        (if k = 2 then (4 * (5 / 72) : ℝ) else 0) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [ite_true, show (1 : ℕ) ≠ 2 by decide, ite_false, add_zero, pow_one]
      have hmono := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_aProfile_mul_shift (q := 2) ha_pos hab (by norm_num))
        (intervalIntegrable_indicator4_div_sq ha_pos hab)
        (fun z _ => div_le_div_of_nonneg_right
          (by simpa [show (2 / 5 : ℝ) * 2 = 4 / 5 by norm_num] using
            aProfile_mul_shift_le (by norm_num : (1 : ℝ) ≤ 2) z) (sq_nonneg z))
      have hint := integral_indicator_Ico_div_sq ha_le (by norm_num : (4 / 5 : ℝ) ≤ 9 / 5) hb_ge
      have hR : TwoBand.Height.intervalMass (4 / 5) (9 / 5) = 25 / 36 := by
        rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
      linarith
    · by_cases hk_eq2 : k = 2
      · subst hk_eq2
        simp only [show (2 : ℕ) ≠ 1 by decide, ite_false, ite_true, zero_add]
        have h22 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
        rw [h22]
        have hmono := intervalIntegral.integral_mono_on hab
          (intervalIntegrable_aProfile_mul_shift (q := 4) ha_pos hab (by norm_num))
          (intervalIntegrable_indicator4_div_sq ha_pos hab)
          (fun z _ => div_le_div_of_nonneg_right
            (by simpa [show (2 / 5 : ℝ) * 4 = 8 / 5 by norm_num] using
              aProfile_mul_shift_le (by norm_num : (1 : ℝ) ≤ 4) z) (sq_nonneg z))
        have hint := integral_indicator_Ico_div_sq (ha_le.trans (by norm_num))
          (by norm_num : (8 / 5 : ℝ) ≤ 9 / 5) hb_ge
        have hR : TwoBand.Height.intervalMass (8 / 5) (9 / 5) = 5 / 72 := by
          rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
        linarith
      · simp only [hk_eq1, hk_eq2, ite_false, add_zero]
        have hk3 : 3 ≤ k := by omega
        have hq : (9 / 2 : ℝ) ≤ (2 : ℝ) ^ k := by
          have h1 : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk3
          linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
        have hzero : ∀ z : ℝ, aProfile z * aProfile (z / (2 : ℝ) ^ k) / z ^ 2 = 0 := fun z => by
          rw [aProfile_mul_shift_eq_zero hq z, zero_div]
        simp_rw [hzero]
        rw [intervalIntegral.integral_zero]
  have hsum_le : (∑ k ∈ Finset.Icc 1 (2 * N),
      ∫ z in a..b, aProfile z * aProfile (z / (2 : ℝ) ^ k) / z ^ 2) ≤
      4 * (25 / 36 + 5 / 72) := by
    calc (∑ k ∈ Finset.Icc 1 (2 * N),
            ∫ z in a..b, aProfile z * aProfile (z / (2 : ℝ) ^ k) / z ^ 2)
        ≤ ∑ k ∈ Finset.Icc 1 (2 * N),
            ((if k = 1 then (4 * (25 / 36) : ℝ) else 0) +
             (if k = 2 then (4 * (5 / 72) : ℝ) else 0)) :=
          Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Icc 1 (2 * N), if k = 1 then (4 * (25 / 36) : ℝ) else 0) +
          (∑ k ∈ Finset.Icc 1 (2 * N), if k = 2 then (4 * (5 / 72) : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = 4 * (25 / 36) + 4 * (5 / 72) := by
          rw [Finset.sum_ite_eq', Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
            ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      _ = 4 * (25 / 36 + 5 / 72) := by ring
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsum_le hlog2_nn
  simpa [a, b, mul_comm] using hmul

theorem Cp0_a_three_le {N : ℕ} (hN : 2 ≤ N) :
    Cp0_a ⟨3, Nat.prime_three⟩ N ≤ 4 * (5 / 18) * Real.log 3 := by
  unfold Cp0_a
  set a : ℝ := (3 : ℝ) ^ (-(N : ℤ))
  set b : ℝ := (3 : ℝ) ^ ((N : ℤ) + 1)
  have ha_pos : 0 < a := zpow_pos (by norm_num) _
  have ha_le : a ≤ 6 / 5 := by
    have h1 : a ≤ (3 : ℝ) ^ (-(2 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega : -(N : ℤ) ≤ -(2 : ℤ))
    have h2 : (3 : ℝ) ^ (-(2 : ℤ)) = 1 / 9 := by norm_num
    rw [h2] at h1; linarith
  have hb_ge : (9 / 5 : ℝ) ≤ b := by
    have h1 : (3 : ℝ) ^ (3 : ℤ) ≤ b :=
      zpow_le_zpow_right₀ (by norm_num) (by omega : (3 : ℤ) ≤ (N : ℤ) + 1)
    have h2 : (3 : ℝ) ^ (3 : ℤ) = 27 := by norm_num
    rw [h2] at h1; linarith
  have hab : a ≤ b := ha_le.trans (by linarith)
  have hterm : ∀ k ∈ Finset.Icc 1 (2 * N),
      (∫ z in a..b, aProfile z * aProfile (z / (3 : ℝ) ^ k) / z ^ 2) ≤
        if k = 1 then (4 * (5 / 18) : ℝ) else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [ite_true, pow_one]
      have hmono := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_aProfile_mul_shift (q := 3) ha_pos hab (by norm_num))
        (intervalIntegrable_indicator4_div_sq ha_pos hab)
        (fun z _ => div_le_div_of_nonneg_right
          (by simpa [show (2 / 5 : ℝ) * 3 = 6 / 5 by norm_num] using
            aProfile_mul_shift_le (by norm_num : (1 : ℝ) ≤ 3) z) (sq_nonneg z))
      have hint := integral_indicator_Ico_div_sq ha_le (by norm_num : (6 / 5 : ℝ) ≤ 9 / 5) hb_ge
      have hR : TwoBand.Height.intervalMass (6 / 5) (9 / 5) = 5 / 18 := by
        rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
      linarith
    · simp only [hk_eq1, ite_false]
      have hk2 : 2 ≤ k := by omega
      have hq : (9 / 2 : ℝ) ≤ (3 : ℝ) ^ k := by
        have h1 : (3 : ℝ) ^ 2 ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk2
        linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
      have hzero : ∀ z : ℝ, aProfile z * aProfile (z / (3 : ℝ) ^ k) / z ^ 2 = 0 := fun z => by
        rw [aProfile_mul_shift_eq_zero hq z, zero_div]
      simp_rw [hzero]
      rw [intervalIntegral.integral_zero]
  have hsum_le : (∑ k ∈ Finset.Icc 1 (2 * N),
      ∫ z in a..b, aProfile z * aProfile (z / (3 : ℝ) ^ k) / z ^ 2) ≤
      4 * (5 / 18) := by
    calc (∑ k ∈ Finset.Icc 1 (2 * N),
            ∫ z in a..b, aProfile z * aProfile (z / (3 : ℝ) ^ k) / z ^ 2)
        ≤ ∑ k ∈ Finset.Icc 1 (2 * N), if k = 1 then (4 * (5 / 18) : ℝ) else 0 :=
          Finset.sum_le_sum hterm
      _ = 4 * (5 / 18) := by
          rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hsum_le hlog3_nn
  simpa [a, b, mul_comm] using hmul

theorem two_mul_Cp0_sum_lt_ten {N : ℕ} (hN : 2 ≤ N) :
    2 * (Cp0_a ⟨2, Nat.prime_two⟩ N + Cp0_a ⟨3, Nat.prime_three⟩ N) < 10 := by
  have h2 := Cp0_a_two_le hN
  have h3 := Cp0_a_three_le hN
  linarith [log_two_lt, log_three_lt]

theorem half_Cp0_sum_le_twelve {N : ℕ} (hN : 2 ≤ N) :
    (1 / 2 : ℝ) * (Cp0_a ⟨2, Nat.prime_two⟩ N + Cp0_a ⟨3, Nat.prime_three⟩ N) ≤ 12 := by
  linarith [two_mul_Cp0_sum_lt_ten hN]

/-! ### 4.3. Archimedean Two-Band Bound `2 * (C_P + D_P) < 18` -/

/-- The single-piece archimedean endpoint kernel `ℋ(u) = log(u/(u-1)) + log(u)/(u-1)`
(`oeis-a274721-direct.tex` line 134). -/
def H_arch (u : ℝ) : ℝ := Real.log (u / (u - 1)) + Real.log u / (u - 1)

theorem H_arch_lt_three {u : ℝ} (hu : (6 / 5 : ℝ) ≤ u) : H_arch u < 3 := by
  unfold H_arch
  have hu_pos : 0 < u := by linarith
  have hu1_pos : 0 < u - 1 := by linarith
  have hfrac : u / (u - 1) ≤ 6 := (div_le_iff₀ hu1_pos).mpr (by linarith)
  have hlog1 : Real.log (u / (u - 1)) < 2 :=
    (Real.log_le_log (div_pos hu_pos hu1_pos) hfrac).trans_lt log_six_lt_two
  have hlog2 : Real.log u / (u - 1) ≤ 1 :=
    (div_le_iff₀ hu1_pos).mpr (by linarith [Real.log_le_sub_one_of_pos hu_pos])
  linarith

/-- Diagonal upper bound for the archimedean form `C_P` on the three disjoint pieces
`[2/5, 4/5)` (order 1), `[4/5, 3/2)` (order 2), `[3/2, 9/5)` (order 1)
(`oeis-a274721-direct.tex` lines 133–135). -/
def C_P_diag : ℝ :=
  (1 / 2 : ℝ) *
    (TwoBand.Height.intervalMass (2 / 5) (4 / 5) * H_arch ((4 / 5) / (2 / 5)) +
     4 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) * H_arch ((3 / 2) / (4 / 5)) +
     TwoBand.Height.intervalMass (3 / 2) (9 / 5) * H_arch ((9 / 5) / (3 / 2)))

/-- Diagonal archimedean form `C_P` including the negative diagonal constant `-(γ + log(2π))`. -/
def C_P_exact : ℝ :=
  C_P_diag - (1 / 2 : ℝ) * (Real.eulerMascheroniConstant + Real.log (2 * Real.pi)) *
    (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + 3 * TwoBand.Height.intervalMass (4 / 5) (3 / 2))

lemma eulerMascheroniConstant_nonneg : 0 ≤ Real.eulerMascheroniConstant := by
  have hstep : ∀ n : ℕ, Real.log ((n + 1 : ℕ) : ℝ) ≤ (harmonic n : ℝ) := by
    intro n
    induction n with
    | zero => simp [harmonic]
    | succ m ih =>
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hlog : Real.log ((m + 1 + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
          ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [← Real.log_div (by positivity) hm1.ne']
        have h1 : Real.log (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
            ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp [hm1.ne']; ring
        rwa [h2] at h1
      linarith
  refine ge_of_tendsto Real.tendsto_harmonic_sub_log ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hn_pos (by push_cast; linarith)
  linarith [hstep n]

theorem C_P_diag_lt_six : C_P_diag < 6 := by
  unfold C_P_diag
  have hR1 : TwoBand.Height.intervalMass (2 / 5) (4 / 5) = 5 / 4 := by
    rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
  have hR2 : TwoBand.Height.intervalMass (4 / 5) (3 / 2) = 7 / 12 := TwoBand.Height.R_J_val
  have hR3 : TwoBand.Height.intervalMass (3 / 2) (9 / 5) = 1 / 9 := by
    rw [TwoBand.Height.R_int_eq (by norm_num) (by norm_num)]; norm_num
  have hH1 : H_arch ((4 / 5 : ℝ) / (2 / 5)) < 3 := H_arch_lt_three (by norm_num)
  have hH2 : H_arch ((3 / 2 : ℝ) / (4 / 5)) < 3 := H_arch_lt_three (by norm_num)
  have hH3 : H_arch ((9 / 5 : ℝ) / (3 / 2)) < 3 := H_arch_lt_three (by norm_num)
  rw [hR1, hR2, hR3]
  linarith

theorem C_P_exact_le_diag : C_P_exact ≤ C_P_diag := by
  unfold C_P_exact
  rw [TwoBand.Height.R_I_val, TwoBand.Height.R_J_val]
  have hlog : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hγ := eulerMascheroniConstant_nonneg
  nlinarith

/-- Worst-sign (`+1`) reflected archimedean double integral `D_P`
(`oeis-a274721-direct.tex` line 136, `application.md` line 42). -/
def D_P_max : ℝ :=
  (1 / 4 : ℝ) *
    ∫ z in (2 / 5 : ℝ)..(9 / 5),
      ∫ z' in (2 / 5 : ℝ)..(9 / 5), aProfile z * aProfile z' / ((z + z') * z * z')

private lemma intervalIntegrable_aProfile_div_id {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun z : ℝ => aProfile z / z) MeasureTheory.volume a b := by
  have hind : ∀ c d : ℝ,
      IntervalIntegrable (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z)
        MeasureTheory.volume a b := fun c d => by
    have hcont : ContinuousOn (fun z : ℝ => (1 : ℝ) / z) (Set.uIcc a b) := by
      refine continuousOn_const.div continuousOn_id fun z hz => ?_
      rw [Set.uIcc_of_le hab] at hz
      exact (lt_of_lt_of_le ha hz.1).ne'
    have hint : IntervalIntegrable (fun z : ℝ => (1 : ℝ) / z) MeasureTheory.volume a b :=
      hcont.intervalIntegrable
    have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z) =
        Set.indicator (Set.Ico c d) (fun z : ℝ => (1 : ℝ) / z) := by
      funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
    rw [heq]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint ⊢
    exact hint.indicator measurableSet_Ico
  have hrew : (fun z : ℝ => aProfile z / z) = fun z : ℝ =>
      Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z / z +
      Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z / z := by
    funext z; unfold aProfile; ring
  rw [hrew]
  exact (hind _ _).add (hind _ _)

lemma integral_aProfile_dB :
    (∫ z in (2 / 5 : ℝ)..(9 / 5), aProfile z / z) = Real.log (135 / 16) := by
  have hrew : (fun z : ℝ => aProfile z / z) = fun z : ℝ =>
      Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z / z +
      Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z / z := by
    funext z; unfold aProfile; ring
  have hind : ∀ c d : ℝ,
      IntervalIntegrable (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z)
        MeasureTheory.volume (2 / 5) (9 / 5) := fun c d => by
    have hcont : ContinuousOn (fun z : ℝ => (1 : ℝ) / z) (Set.uIcc (2 / 5 : ℝ) (9 / 5)) := by
      refine continuousOn_const.div continuousOn_id fun z hz => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz; linarith [hz.1]
    have hint : IntervalIntegrable (fun z : ℝ => (1 : ℝ) / z) MeasureTheory.volume (2 / 5) (9 / 5) :=
      hcont.intervalIntegrable
    have heq : (fun z : ℝ => Set.indicator (Set.Ico c d) (fun _ => (1 : ℝ)) z / z) =
        Set.indicator (Set.Ico c d) (fun z : ℝ => (1 : ℝ) / z) := by
      funext z; by_cases h : z ∈ Set.Ico c d <;> simp [h]
    rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hint
    exact hint.indicator measurableSet_Ico
  rw [hrew, intervalIntegral.integral_add (hind _ _) (hind _ _)]
  have hI : (∫ z in (2 / 5 : ℝ)..(9 / 5),
      Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z / z) =
      Real.log ((9 / 5 : ℝ) / (2 / 5)) := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : Set.EqOn (fun z : ℝ => Set.indicator (Set.Ico (2 / 5 : ℝ) (9 / 5)) (fun _ => (1 : ℝ)) z / z)
        (fun z : ℝ => (1 : ℝ) / z) (Set.Ioo (2 / 5 : ℝ) (9 / 5)) := fun z hz => by
      have hm : z ∈ Set.Ico (2 / 5 : ℝ) (9 / 5) := ⟨hz.1.le, hz.2⟩
      simp [hm]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    exact integral_one_div_of_pos (by norm_num) (by norm_num)
  have hJ : (∫ z in (2 / 5 : ℝ)..(9 / 5),
      Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z / z) =
      Real.log ((3 / 2 : ℝ) / (4 / 5)) := by
    have heq : (fun z : ℝ => Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun _ => (1 : ℝ)) z / z) =
        Set.indicator (Set.Ico (4 / 5 : ℝ) (3 / 2)) (fun z : ℝ => (1 : ℝ) / z) := by
      funext z; by_cases h : z ∈ Set.Ico (4 / 5 : ℝ) (3 / 2) <;> simp [h]
    rw [heq, intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.setIntegral_indicator measurableSet_Ico]
    have hinter : Set.Ioc (2 / 5 : ℝ) (9 / 5) ∩ Set.Ico (4 / 5 : ℝ) (3 / 2) =
        Set.Ico (4 / 5 : ℝ) (3 / 2) := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ico]
      exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩⟩
    rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    exact integral_one_div_of_pos (by norm_num) (by norm_num)
  rw [hI, hJ, ← Real.log_mul (by norm_num) (by norm_num)]
  congr 1; norm_num

theorem D_P_max_lt : D_P_max < 45 / 16 := by
  unfold D_P_max
  have hint_a : IntervalIntegrable (fun z : ℝ => aProfile z / z) MeasureTheory.volume (2 / 5) (9 / 5) :=
    intervalIntegrable_aProfile_div_id (by norm_num) (by norm_num)
  have ha_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_a
  have hint_phi : ∀ z ∈ Set.Icc (2 / 5 : ℝ) (9 / 5),
      IntervalIntegrable (fun z' : ℝ => aProfile z' / ((z + z') * z'))
        MeasureTheory.volume (2 / 5) (9 / 5) := fun z hz => by
    have hrew' : (fun z' : ℝ => aProfile z' / ((z + z') * z')) =
        fun z' : ℝ => (1 / (z + z')) * (aProfile z' / z') := by
      funext z'; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew', intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun z' : ℝ => (1 : ℝ) / (z + z'))
        (MeasureTheory.volume.restrict (Set.Ioc (2 / 5 : ℝ) (9 / 5))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine continuousOn_const.div (continuousOn_const.add continuousOn_id) fun z' hz' => ?_
      linarith [hz.1, hz'.1]
    have hbd : ∀ z' ∈ Set.Ioc (2 / 5 : ℝ) (9 / 5), ‖(1 : ℝ) / (z + z')‖ ≤ 5 / 4 := fun z' hz' => by
      rw [Real.norm_of_nonneg (one_div_nonneg.mpr (by linarith [hz.1, hz'.1]))]
      exact (div_le_iff₀ (by linarith [hz.1, hz'.1])).mpr (by linarith [hz.1, hz'.1])
    exact ha_Ioc.bdd_mul (c := 5 / 4) hmeas
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbd))
  have hinner_int : ∀ z ∈ Set.Icc (2 / 5 : ℝ) (9 / 5),
      IntervalIntegrable (fun z' : ℝ => aProfile z * aProfile z' / ((z + z') * z * z'))
        MeasureTheory.volume (2 / 5) (9 / 5) := fun z hz => by
    have hrew : (fun z' : ℝ => aProfile z * aProfile z' / ((z + z') * z * z')) =
        fun z' : ℝ => (aProfile z / z) * (aProfile z' / ((z + z') * z')) := by
      funext z'; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hrew]
    exact (hint_phi z hz).const_mul (aProfile z / z)
  have hinner_le : ∀ z ∈ Set.Icc (2 / 5 : ℝ) (9 / 5),
      (∫ z' in (2 / 5 : ℝ)..(9 / 5), aProfile z * aProfile z' / ((z + z') * z * z')) ≤
        (5 / 4 : ℝ) * (aProfile z / z) * Real.log (135 / 16) := fun z hz => by
    rw [← integral_aProfile_dB, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) (hinner_int z hz)
      (hint_a.const_mul _) fun z' hz' => ?_
    have hz_pos : 0 < z := by linarith [hz.1]
    have hz'_pos : 0 < z' := by linarith [hz'.1]
    have hsum_ge : (4 / 5 : ℝ) ≤ z + z' := by linarith [hz.1, hz'.1]
    have hinv : (1 : ℝ) / (z + z') ≤ 5 / 4 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hfac_nn : 0 ≤ (aProfile z / z) * (aProfile z' / z') :=
      mul_nonneg (div_nonneg (aProfile_nonneg z) hz_pos.le) (div_nonneg (aProfile_nonneg z') hz'_pos.le)
    calc aProfile z * aProfile z' / ((z + z') * z * z')
        = (1 / (z + z')) * ((aProfile z / z) * (aProfile z' / z')) := by
            simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (5 / 4) * ((aProfile z / z) * (aProfile z' / z')) :=
          mul_le_mul_of_nonneg_right hinv hfac_nn
      _ = (5 / 4) * (aProfile z / z) * (aProfile z' / z') := by ring
  have houter_int : IntervalIntegrable
      (fun z : ℝ => ∫ z' in (2 / 5 : ℝ)..(9 / 5), aProfile z * aProfile z' / ((z + z') * z * z'))
      MeasureTheory.volume (2 / 5) (9 / 5) := by
    have hrew : ∀ z : ℝ,
        (∫ z' in (2 / 5 : ℝ)..(9 / 5), aProfile z * aProfile z' / ((z + z') * z * z')) =
        (aProfile z / z) * (∫ z' in (2 / 5 : ℝ)..(9 / 5), aProfile z' / ((z + z') * z')) := fun z => by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z' _ => ?_
      simp only [div_eq_mul_inv, mul_inv]; ring
    simp_rw [hrew]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hcont_phi : ContinuousOn
        (fun z : ℝ => ∫ z' in (2 / 5 : ℝ)..(9 / 5), aProfile z' / ((z + z') * z'))
        (Set.Icc (2 / 5 : ℝ) (9 / 5)) := by
      refine Metric.continuousOn_iff.mpr fun z hz ε hε => ?_
      set L : ℝ := (25 / 16 : ℝ) * Real.log (135 / 16)
      have hL_pos : 0 < L := by
        have : 0 < Real.log (135 / 16 : ℝ) := Real.log_pos (by norm_num)
        positivity
      refine ⟨ε / L, div_pos hε hL_pos, fun w hw hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hint_z := hint_phi z hz
      have hint_w := hint_phi w hw
      rw [← intervalIntegral.integral_sub hint_w hint_z]
      calc |∫ z' in (2 / 5 : ℝ)..(9 / 5), (aProfile z' / ((w + z') * z') - aProfile z' / ((z + z') * z'))|
          ≤ ∫ z' in (2 / 5 : ℝ)..(9 / 5), |aProfile z' / ((w + z') * z') - aProfile z' / ((z + z') * z')| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ z' in (2 / 5 : ℝ)..(9 / 5), ((25 / 16 : ℝ) * |w - z|) * (aProfile z' / z') := by
            refine intervalIntegral.integral_mono_on (by norm_num) (hint_w.sub hint_z).abs
              (hint_a.const_mul _) fun z' hz' => ?_
            have h1 : 0 < w + z' := by linarith [hw.1, hz'.1]
            have h2 : 0 < z + z' := by linarith [hz.1, hz'.1]
            have h3 : 0 < z' := by linarith [hz'.1]
            have hdiff : aProfile z' / ((w + z') * z') - aProfile z' / ((z + z') * z') =
                (-(w - z) / ((w + z') * (z + z'))) * (aProfile z' / z') := by
              field_simp [h1.ne', h2.ne', h3.ne']; ring
            rw [hdiff, abs_mul, abs_div, abs_neg,
              abs_of_nonneg (mul_nonneg h1.le h2.le),
              abs_of_nonneg (div_nonneg (aProfile_nonneg z') h3.le)]
            have hden : (16 / 25 : ℝ) ≤ (w + z') * (z + z') := by
              nlinarith [hw.1, hz.1, hz'.1]
            have hdiv : |w - z| / ((w + z') * (z + z')) ≤ (25 / 16 : ℝ) * |w - z| := by
              rw [div_le_iff₀ (mul_pos h1 h2)]
              nlinarith [abs_nonneg (w - z)]
            exact mul_le_mul_of_nonneg_right hdiv (div_nonneg (aProfile_nonneg z') h3.le)
        _ = ((25 / 16 : ℝ) * |w - z|) * Real.log (135 / 16) := by
            rw [intervalIntegral.integral_const_mul, integral_aProfile_dB]
        _ = |w - z| * L := by dsimp [L]; ring
        _ < (ε / L) * L := mul_lt_mul_of_pos_right hdist hL_pos
        _ = ε := div_mul_cancel₀ ε hL_pos.ne'
    have hbd_phi : ∀ z ∈ Set.Ioc (2 / 5 : ℝ) (9 / 5),
        ‖∫ z' in (2 / 5 : ℝ)..(9 / 5), aProfile z' / ((z + z') * z')‖ ≤
          (5 / 4 : ℝ) * Real.log (135 / 16) := fun z hz => by
      have hz_Icc : z ∈ Set.Icc (2 / 5 : ℝ) (9 / 5) := Set.Ioc_subset_Icc_self hz
      have hnn : 0 ≤ ∫ z' in (2 / 5 : ℝ)..(9 / 5), aProfile z' / ((z + z') * z') := by
        refine intervalIntegral.integral_nonneg (by norm_num) fun z' hz' => ?_
        have : 0 < (z + z') * z' := by nlinarith [hz_Icc.1, hz'.1]
        exact div_nonneg (aProfile_nonneg z') this.le
      rw [Real.norm_of_nonneg hnn, ← integral_aProfile_dB, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num) (hint_phi z hz_Icc)
        (hint_a.const_mul _) fun z' hz' => ?_
      have hsum : 0 < z + z' := by linarith [hz_Icc.1, hz'.1]
      have hinv : (1 : ℝ) / (z + z') ≤ 5 / 4 := (div_le_iff₀ hsum).mpr (by linarith [hz_Icc.1, hz'.1])
      calc aProfile z' / ((z + z') * z')
          = (1 / (z + z')) * (aProfile z' / z') := by
              simp only [div_eq_mul_inv, mul_inv]; ring
        _ ≤ (5 / 4) * (aProfile z' / z') :=
            mul_le_mul_of_nonneg_right hinv (div_nonneg (aProfile_nonneg z') (by linarith [hz'.1]))
    have hcomm : (fun z : ℝ => (aProfile z / z) *
        (∫ z' in (2 / 5 : ℝ)..(9 / 5), aProfile z' / ((z + z') * z'))) =
        fun z : ℝ => (∫ z' in (2 / 5 : ℝ)..(9 / 5), aProfile z' / ((z + z') * z')) * (aProfile z / z) := by
      funext z; ring
    rw [hcomm]
    exact ha_Ioc.bdd_mul
      ((hcont_phi.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hbd_phi))
  have houter_le :
      (∫ z in (2 / 5 : ℝ)..(9 / 5),
        ∫ z' in (2 / 5 : ℝ)..(9 / 5), aProfile z * aProfile z' / ((z + z') * z * z')) ≤
      (5 / 4 : ℝ) * (Real.log (135 / 16)) ^ 2 := by
    have hconst_int : IntervalIntegrable
        (fun z : ℝ => (5 / 4 : ℝ) * (aProfile z / z) * Real.log (135 / 16))
        MeasureTheory.volume (2 / 5) (9 / 5) :=
      (hint_a.const_mul (5 / 4 : ℝ)).mul_const _
    have hmono := intervalIntegral.integral_mono_on (by norm_num) houter_int hconst_int hinner_le
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_aProfile_dB] at hmono
    linarith [show (5 / 4 : ℝ) * Real.log (135 / 16) * Real.log (135 / 16) =
      (5 / 4 : ℝ) * (Real.log (135 / 16)) ^ 2 by ring]
  have hlog_pos : 0 < Real.log (135 / 16 : ℝ) := Real.log_pos (by norm_num)
  have hsq_lt : (Real.log (135 / 16 : ℝ)) ^ 2 < 9 := by
    nlinarith [log_135_div_16_lt_three]
  nlinarith

theorem two_mul_CP_add_DP_lt_18 : 2 * (C_P_diag + D_P_max) < 18 := by
  linarith [C_P_diag_lt_six, D_P_max_lt]

theorem two_mul_CP_exact_add_DP_lt_18 : 2 * (C_P_exact + D_P_max) < 18 := by
  linarith [C_P_exact_le_diag, two_mul_CP_add_DP_lt_18]

/-! ### 4.4. Local Fontaine Derivative Bounds (`placeD_le_val_D`) at All Primes -/

section LocalDerivativeBounds

open OAI.NumberTheory.Transcendence.Arith.Local

variable {p : Nat.Primes} (F : Fontaine p)

private lemma norm_D_sum_sub_le_of_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ_[p])
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) :
    ‖F.D (∑ i ∈ s, f i) - ∑ i ∈ s, F.D (f i)‖ ≤ R := by
  induction s using Finset.induction_on with
  | empty => simp [hR]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsum_le : ‖∑ i ∈ s', f i‖ ≤ R :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
    have hadd := F.D_add (f a) (∑ i ∈ s', f i)
    have hsplit : F.D (f a + ∑ i ∈ s', f i) - (F.D (f a) + ∑ i ∈ s', F.D (f i)) =
        (F.D (f a + ∑ i ∈ s', f i) - F.D (f a) - F.D (∑ i ∈ s', f i)) +
        (F.D (∑ i ∈ s', f i) - ∑ i ∈ s', F.D (f i)) := by ring
    rw [hsplit]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact hadd.trans (max_le (hf a (Finset.mem_insert_self a s')) hsum_le)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private lemma norm_D_add_le {x y : ℂ_[p]} {B : ℝ}
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hDx : ‖F.D x‖ ≤ B) (hDy : ‖F.D y‖ ≤ B) :
    ‖F.D (x + y)‖ ≤ B := by
  have h1 := F.D_add x y
  have hrew : F.D (x + y) = (F.D (x + y) - F.D x - F.D y) + (F.D x + F.D y) := by ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact h1.trans (max_le hx hy)
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDx hDy)

private lemma norm_D_neg_le {x : ℂ_[p]} {B : ℝ} (hx : ‖x‖ ≤ B) (hDx : ‖F.D x‖ ≤ B) :
    ‖F.D (-x)‖ ≤ B := by
  have h1 := TwoBand.Height.norm_D_neg_add_le F x
  have hrew : F.D (-x) = (F.D (-x) + F.D x) + (-F.D x) := by ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans hx) ?_)
  rwa [norm_neg]

private lemma norm_D_sub_le_bound {x y : ℂ_[p]} {B : ℝ}
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hDx : ‖F.D x‖ ≤ B) (hDy : ‖F.D y‖ ≤ B) :
    ‖F.D (x - y)‖ ≤ B := by
  rw [sub_eq_add_neg]
  exact norm_D_add_le F hx (by rwa [norm_neg]) hDx (norm_D_neg_le F hy hDy)

private lemma norm_D_mul_le_bound {x y : ℂ_[p]} {B : ℝ}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hB : 1 ≤ B) (hDx : ‖F.D x‖ ≤ B) (hDy : ‖F.D y‖ ≤ B) :
    ‖F.D (x * y)‖ ≤ B := by
  have h1 := F.D_mul x y
  have hrew : F.D (x * y) = (F.D (x * y) - x * F.D y - y * F.D x) + (x * F.D y + y * F.D x) := by
    ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact h1.trans (((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy).trans hB)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hDy
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans hDx

private lemma norm_D_mul_sharp {x y : ℂ_[p]} {C : ℝ}
    (hx : ‖x‖ ≤ 1) (hDx : ‖F.D x‖ ≤ 1) (hy : ‖y‖ ≤ C) (hDy : ‖F.D y‖ ≤ C) :
    ‖F.D (x * y)‖ ≤ C := by
  have h1 := F.D_mul x y
  have hrew : F.D (x * y) = (F.D (x * y) - x * F.D y - y * F.D x) + (x * F.D y + y * F.D x) := by
    ring
  rw [hrew]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hDy
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hDx).trans hy

include F in
private lemma norm_intCast_le_one (z : ℤ) : ‖(z : ℂ_[p])‖ ≤ 1 := by
  cases z with
  | ofNat n => simpa using TwoBand.Height.norm_natCast_le_one F n
  | negSucc n =>
    rw [Int.cast_negSucc, norm_neg]
    simpa [Nat.cast_add, Nat.cast_one] using TwoBand.Height.norm_natCast_le_one F (n + 1)

/-- Sharp bound on `F.D (p^j)` for `j ≥ 1`: `‖F.D (p^j)‖ ≤ p * ‖p^j‖`. -/
private lemma norm_D_prime_pow_le {j : ℕ} (hj : 1 ≤ j) :
    ‖F.D ((p.val : ℂ_[p]) ^ j)‖ ≤ (p.val : ℝ) * ‖(p.val : ℂ_[p]) ^ j‖ := by
  have hpow := TwoBand.Height.norm_D_pow_sub_le F j (p.val : ℂ_[p])
  rw [TwoBand.Height.D_p_eq_one F, mul_one] at hpow
  have hrew : F.D ((p.val : ℂ_[p]) ^ j) =
      (F.D ((p.val : ℂ_[p]) ^ j) - (j : ℂ_[p]) * (p.val : ℂ_[p]) ^ (j - 1)) +
      (j : ℂ_[p]) * (p.val : ℂ_[p]) ^ (j - 1) := by ring
  rw [hrew]
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ := OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
  have hshift : ‖(p.val : ℂ_[p])‖ ^ (j - 1) = (p.val : ℝ) * ‖(p.val : ℂ_[p]) ^ j‖ := by
    rw [norm_pow, hnorm_p]
    have hj_eq : j = (j - 1) + 1 := by omega
    conv_rhs => rw [hj_eq, pow_succ]
    field_simp [hp_pos.ne']
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine hpow.trans ?_
    rw [norm_pow]
    nlinarith [pow_nonneg (norm_nonneg (p.val : ℂ_[p])) j]
  · rw [norm_mul, norm_pow, hshift]
    exact mul_le_of_le_one_left (by positivity) (TwoBand.Height.norm_natCast_le_one F j)

/-- For any positive integer `m` divisible by `p`, `‖F.D m‖ ≤ p * ‖m‖`. -/
private lemma norm_D_natCast_dvd_le {m : ℕ} (hm0 : m ≠ 0) (hdvd : p.val ∣ m) :
    ‖F.D (m : ℂ_[p])‖ ≤ (p.val : ℝ) * ‖(m : ℂ_[p])‖ := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  set j := padicValNat p.val m
  have hj1 : 1 ≤ j := one_le_padicValNat_of_dvd hm0 hdvd
  set m₀ := m / p.val ^ j
  have hfac : p.val ^ j * m₀ = m := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hm₀_ndvd : ¬ p.val ∣ m₀ := by
    intro h
    obtain ⟨t, ht⟩ := h
    have hpow : p.val ^ (j + 1) ∣ m := ⟨t, by
      calc m = p.val ^ j * m₀ := hfac.symm
        _ = p.val ^ j * (p.val * t) := by rw [ht]
        _ = p.val ^ (j + 1) * t := by rw [pow_succ]; ring⟩
    have hle := (padicValNat_dvd_iff_le hm0).mp hpow
    omega
  have hm₀_norm : ‖(m₀ : ℂ_[p])‖ = 1 := by
    apply le_antisymm (TwoBand.Height.norm_natCast_le_one F m₀)
    have hcop : Nat.Coprime p.val m₀ := p.prop.coprime_iff_not_dvd.mpr hm₀_ndvd
    have hbez : (1 : ℤ) = (p.val : ℤ) * Nat.gcdA p.val m₀ + (m₀ : ℤ) * Nat.gcdB p.val m₀ := by
      simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab p.val m₀
    have hbezC : (1 : ℂ_[p]) = (p.val : ℂ_[p]) * (Nat.gcdA p.val m₀ : ℂ_[p]) +
        (m₀ : ℂ_[p]) * (Nat.gcdB p.val m₀ : ℂ_[p]) := by exact_mod_cast hbez
    have h1_le : (1 : ℝ) ≤ max ‖(p.val : ℂ_[p]) * (Nat.gcdA p.val m₀ : ℂ_[p])‖
        ‖(m₀ : ℂ_[p]) * (Nat.gcdB p.val m₀ : ℂ_[p])‖ := by
      have htri := IsUltrametricDist.norm_add_le_max
        ((p.val : ℂ_[p]) * (Nat.gcdA p.val m₀ : ℂ_[p]))
        ((m₀ : ℂ_[p]) * (Nat.gcdB p.val m₀ : ℂ_[p]))
      rwa [← hbezC, norm_one] at htri
    have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
      OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
    have hp_lt1 : ‖(p.val : ℂ_[p]) * (Nat.gcdA p.val m₀ : ℂ_[p])‖ < 1 := by
      rw [norm_mul, hnorm_p]
      have hinv_lt : (p.val : ℝ)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; exact_mod_cast p.prop.one_lt
      calc (p.val : ℝ)⁻¹ * ‖(Nat.gcdA p.val m₀ : ℂ_[p])‖
          ≤ (p.val : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (by positivity)
        _ < 1 := by linarith
    have hm₀_mul : (1 : ℝ) ≤ ‖(m₀ : ℂ_[p]) * (Nat.gcdB p.val m₀ : ℂ_[p])‖ := by
      rcases le_max_iff.mp h1_le with hbad | hok
      · exfalso; linarith
      · exact hok
    rw [norm_mul] at hm₀_mul
    calc (1 : ℝ) ≤ ‖(m₀ : ℂ_[p])‖ * ‖(Nat.gcdB p.val m₀ : ℂ_[p])‖ := hm₀_mul
      _ ≤ ‖(m₀ : ℂ_[p])‖ * 1 := mul_le_mul_of_nonneg_left (norm_intCast_le_one F _) (norm_nonneg _)
      _ = ‖(m₀ : ℂ_[p])‖ := mul_one _
  have hcast : (m : ℂ_[p]) = (m₀ : ℂ_[p]) * (p.val : ℂ_[p]) ^ j := by
    rw [← hfac]; push_cast; ring
  rw [hcast]
  have hnorm_eq : ‖(m₀ : ℂ_[p]) * (p.val : ℂ_[p]) ^ j‖ = ‖(p.val : ℂ_[p]) ^ j‖ := by
    rw [norm_mul, hm₀_norm, one_mul]
  rw [hnorm_eq]
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  exact norm_D_mul_sharp F hm₀_norm.le (TwoBand.Height.norm_D_natCast_le_one F m₀)
    (by nlinarith [norm_nonneg ((p.val : ℂ_[p]) ^ j)]) (norm_D_prime_pow_le F hj1)

private lemma norm_D_i0_of_odd {k : ℕ} (σ : E0 k →+* ℂ_[p])
    (h2 : ‖(2 : ℂ_[p])‖ = 1) (hi : ‖σ (i0 k)‖ = 1) :
    ‖F.D (σ (i0 k))‖ ≤ 1 := by
  let Pi : ℤ[X] := Polynomial.X ^ 2 + 1
  have hroot : (Pi.map (Int.castRingHom ℂ_[p])).eval (σ (i0 k)) = 0 := by
    simp [Pi, ← map_pow, i0_sq]
  have hderiv : (Pi.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (i0 k)) = 2 * σ (i0 k) := by
    have hd : Pi.derivative = 2 * Polynomial.X := by
      dsimp [Pi]; simp [Polynomial.derivative_pow]
    rw [hd]; simp
  have hunram : ‖(Pi.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (i0 k))‖ = 1 := by
    rw [hderiv, norm_mul, h2, hi, one_mul]
  exact TwoBand.Height.norm_D_le_one_of_unram_int_root F Pi hi.le hroot hunram

private lemma norm_D_zeta0_of_ne_three {k : ℕ} (σ : E0 k →+* ℂ_[p])
    (h3 : ‖(3 : ℂ_[p])‖ = 1) (hζ : ‖σ (zeta0 k)‖ ≤ 1) :
    ‖F.D (σ (zeta0 k))‖ ≤ 1 := by
  let Pζ : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hroot : (Pζ.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 k)) = 0 := by
    simp only [Pζ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have := congrArg σ (zeta0_sq_add k); simpa using this
  have hderiv : (Pζ.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 k)) =
      2 * σ (zeta0 k) + 1 := by
    have hd : Pζ.derivative = 2 * Polynomial.X + 1 := by
      dsimp [Pζ]; simp [Polynomial.derivative_pow]
    rw [hd]; simp
  have hunram : ‖(Pζ.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 k))‖ = 1 := by
    rw [hderiv]
    have hsq : (2 * σ (zeta0 k) + 1) ^ 2 = -(3 : ℂ_[p]) := by
      have hz := congrArg σ (zeta0_sq_add k); simp only [map_add, map_pow, map_one, map_zero] at hz
      linear_combination 4 * hz
    have hnsq : ‖2 * σ (zeta0 k) + 1‖ ^ 2 = 1 := by
      rw [← norm_pow, hsq, norm_neg, h3]
    nlinarith [norm_nonneg (2 * σ (zeta0 k) + 1)]
  exact TwoBand.Height.norm_D_le_one_of_unram_int_root F Pζ hζ hroot hunram

private lemma norm_D_of_poly_U_i {k : ℕ} (σ : E0 k →+* ℂ_[p])
    (hU : ‖σ (U0 k)‖ = 1) (hi : ‖σ (i0 k)‖ = 1) (h2Di : ‖(2 : ℂ_[p]) * F.D (σ (i0 k))‖ ≤ 1) :
    ‖(6 : ℂ_[p]) * σ (U0 k) ^ 2 * σ (i0 k) * σ (sM0 k) * F.D (σ (U0 k))‖ ≤ 1 := by
  let c3 : ℂ_[p] := -(2 * (k : ℂ_[p]) * σ (i0 k))
  let f : (ℂ_[p])[X] := Polynomial.X ^ 6 + Polynomial.C c3 * Polynomial.X ^ 3 + 1
  have hc3_norm : ‖c3‖ ≤ 1 := by
    dsimp [c3]
    rw [norm_neg, norm_mul, norm_mul, hi, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (TwoBand.Height.norm_natCast_le_one F 2)).trans
      (TwoBand.Height.norm_natCast_le_one F k)
  have hc3_D : ‖F.D c3‖ ≤ 1 := by
    have hmul_D : ‖F.D (2 * (k : ℂ_[p]) * σ (i0 k))‖ ≤ 1 := by
      have h2k : ‖((2 * k : ℕ) : ℂ_[p])‖ ≤ 1 := TwoBand.Height.norm_natCast_le_one F (2 * k)
      have h2k_D : ‖F.D ((2 * k : ℕ) : ℂ_[p])‖ ≤ 1 := TwoBand.Height.norm_D_natCast_le_one F (2 * k)
      have h1 := F.D_mul ((2 * k : ℕ) : ℂ_[p]) (σ (i0 k))
      have hrew : ((2 * k : ℕ) : ℂ_[p]) * σ (i0 k) = 2 * (k : ℂ_[p]) * σ (i0 k) := by
        push_cast; ring
      rw [← hrew]
      have hsplit : F.D (((2 * k : ℕ) : ℂ_[p]) * σ (i0 k)) =
          (F.D (((2 * k : ℕ) : ℂ_[p]) * σ (i0 k)) - ((2 * k : ℕ) : ℂ_[p]) * F.D (σ (i0 k)) -
            σ (i0 k) * F.D ((2 * k : ℕ) : ℂ_[p])) +
          (((2 * k : ℕ) : ℂ_[p]) * F.D (σ (i0 k)) + σ (i0 k) * F.D ((2 * k : ℕ) : ℂ_[p])) := by ring
      rw [hsplit]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · exact h1.trans ((mul_le_of_le_one_left (norm_nonneg _) h2k).trans hi.le)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · have hterm : ((2 * k : ℕ) : ℂ_[p]) * F.D (σ (i0 k)) =
              (k : ℂ_[p]) * ((2 : ℂ_[p]) * F.D (σ (i0 k))) := by push_cast; ring
          rw [hterm, norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (TwoBand.Height.norm_natCast_le_one F k)).trans h2Di
        · rw [norm_mul, hi, one_mul]; exact h2k_D
    exact norm_D_neg_le F (by simpa [c3] using hc3_norm) hmul_D
  have hf_int : ∀ i, ‖f.coeff i‖ ≤ 1 := by
    intro i
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_one]
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases h3 : i = 3
      · subst h3; simpa using hc3_norm
      · by_cases h6 : i = 6
        · subst h6; simp
        · simp [h0, h3, h6]
  have hf_D : ∀ i, ‖F.D (f.coeff i)‖ ≤ 1 := by
    intro i
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_one]
    by_cases h0 : i = 0
    · subst h0; simpa using TwoBand.Height.norm_D_natCast_le_one F 1
    · by_cases h3 : i = 3
      · subst h3; simpa using hc3_D
      · by_cases h6 : i = 6
        · subst h6; simpa using TwoBand.Height.norm_D_natCast_le_one F 1
        · simp [h0, h3, h6]
  have hroot : f.eval (σ (U0 k)) = 0 := by
    simp only [f, c3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    have hp := congrArg σ (U0_poly_i k)
    simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_one, map_zero,
      map_ofNat] at hp
    linear_combination hp
  have hderiv : f.derivative.eval (σ (U0 k)) = 6 * σ (U0 k) ^ 2 * σ (i0 k) * σ (sM0 k) := by
    have hd : f.derivative = Polynomial.C (6 : ℂ_[p]) * Polynomial.X ^ 5 +
        Polynomial.C (3 * c3) * Polynomial.X ^ 2 := by
      dsimp [f]
      simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_C_mul,
        Polynomial.derivative_one, Polynomial.derivative_X, mul_one, add_zero]
      simp only [Nat.cast_ofNat, map_mul]
      ring
    rw [hd]
    simp only [c3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    have hcube := congrArg σ (U0_cube k)
    simp only [delta0, map_mul, map_add, map_pow, map_natCast] at hcube
    linear_combination 6 * σ (U0 k) ^ 2 * hcube
  have hbound := TwoBand.Height.norm_deriv_mul_D_le_of_poly F f hf_int le_rfl hf_D hU.le hroot
  rwa [hderiv] at hbound

private lemma norm_D_mu6_le_one {k : ℕ} (σ : E0 k →+* ℂ_[p])
    (hζ : ‖σ (zeta0 k)‖ = 1) (hDζ : ‖F.D (σ (zeta0 k))‖ ≤ 1) (j : Fin 6) :
    ‖F.D (σ (mu6 k j))‖ ≤ 1 := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1 := by simpa using TwoBand.Height.norm_D_natCast_le_one F 1
  have hDζ2 : ‖F.D (σ (zeta0 k) ^ 2)‖ ≤ 1 := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le le_rfl hDζ hDζ
  have hζ2 : ‖σ (zeta0 k) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases j
  · simpa [mu6] using hD1
  · simpa [mu6] using hDζ
  · simpa [mu6] using hDζ2
  · simpa [mu6] using norm_D_neg_le F (by simp) hD1
  · simpa [mu6] using norm_D_neg_le F hζ.le hDζ
  · simpa [mu6] using norm_D_neg_le F hζ2 hDζ2

private lemma norm_D_crossCoeff6_le_one {k : ℕ} (σ : E0 k →+* ℂ_[p])
    (hζ : ‖σ (zeta0 k)‖ = 1) (hDζ : ‖F.D (σ (zeta0 k))‖ ≤ 1) (j : Fin 6) :
    ‖F.D (σ (crossCoeff6 k j))‖ ≤ 1 := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1 := by simpa using TwoBand.Height.norm_D_natCast_le_one F 1
  have hDζ2 : ‖F.D (σ (zeta0 k) ^ 2)‖ ≤ 1 := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le le_rfl hDζ hDζ
  have hζ2 : ‖σ (zeta0 k) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases j
  · simpa [crossCoeff6] using hD1
  · simpa [crossCoeff6] using hDζ
  · simpa [crossCoeff6] using norm_D_neg_le F hζ2 hDζ2
  · simpa [crossCoeff6] using norm_D_sub_le_bound F hζ.le hζ2 hDζ hDζ2
  · simpa [crossCoeff6] using norm_D_sub_le_bound F (by simp) hζ2 hD1 hDζ2
  · simpa [crossCoeff6] using norm_D_sub_le_bound F hζ.le (by simp) hDζ hD1

private lemma norm_D_pivotConst6_le_one {k : ℕ} (σ : E0 k →+* ℂ_[p])
    (hζ : ‖σ (zeta0 k)‖ = 1) (hDζ : ‖F.D (σ (zeta0 k))‖ ≤ 1) (j : Fin 6) :
    ‖F.D (σ (pivotConst6 k j))‖ ≤ 1 := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1 := by simpa using TwoBand.Height.norm_D_natCast_le_one F 1
  have hDζ2 : ‖F.D (σ (zeta0 k) ^ 2)‖ ≤ 1 := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le le_rfl hDζ hDζ
  have hζ2 : ‖σ (zeta0 k) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases j
  · simpa [pivotConst6] using norm_D_sub_le_bound F hζ.le hζ2 hDζ hDζ2
  · simpa [pivotConst6] using norm_D_sub_le_bound F (by simp) hζ.le hD1 hDζ
  · simpa [pivotConst6] using norm_D_sub_le_bound F (by simp) hζ2 hD1 hDζ2
  · simpa [pivotConst6] using hD1
  · simpa [pivotConst6] using norm_D_neg_le F hζ2 hDζ2
  · simpa [pivotConst6] using norm_D_neg_le F hζ.le hDζ

private lemma norm_D_pivotLin6_le_one {k : ℕ} (σ : E0 k →+* ℂ_[p])
    (hζ : ‖σ (zeta0 k)‖ = 1) (hDζ : ‖F.D (σ (zeta0 k))‖ ≤ 1) (j : Fin 6) :
    ‖F.D (σ (pivotLin6 k j))‖ ≤ 1 := by
  have hD1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1 := by simpa using TwoBand.Height.norm_D_natCast_le_one F 1
  have hDζ2 : ‖F.D (σ (zeta0 k) ^ 2)‖ ≤ 1 := by
    rw [sq]; exact norm_D_mul_le_bound F hζ.le hζ.le le_rfl hDζ hDζ
  have hζ2 : ‖σ (zeta0 k) ^ 2‖ ≤ 1 := by rw [norm_pow, hζ, one_pow]
  fin_cases j
  · simpa [pivotLin6] using norm_D_neg_le F hζ2 hDζ2
  · simpa [pivotLin6] using norm_D_neg_le F (by simp) hD1
  · simpa [pivotLin6] using norm_D_neg_le F (by simp) hD1
  · simpa [pivotLin6] using hDζ
  · simpa [pivotLin6] using norm_D_neg_le F (by simp) hD1
  · simpa [pivotLin6] using norm_D_neg_le F (by simp) hD1

private lemma isIntegral_pivotLin6 (k : ℕ) (j : Fin 6) : IsIntegral ℤ (pivotLin6 k j) := by
  fin_cases j
  · exact ((isIntegral_zeta0 k).pow 2).neg
  · exact isIntegral_one.neg
  · exact isIntegral_one.neg
  · exact isIntegral_zeta0 k
  · exact isIntegral_one.neg
  · exact isIntegral_one.neg

private lemma to_νR_of_norm_D_le {x : ℂ_[p]} {B d : ℝ}
    (hle : ‖F.D x‖ ≤ B) (hd : d ≤ -Real.log B) :
    F.D x = 0 ∨ d ≤ TwoBand.Height.νR (F.D x) := by
  by_cases h0 : F.D x = 0
  · exact Or.inl h0
  · refine Or.inr (hd.trans ?_)
    unfold TwoBand.Height.νR
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr h0) hle)

/-- Steps 1–3 for `p > 3, p ∣ M`: `‖F.D (σ (U0 k - mu6 k j0))‖ ≤ p * ‖σ (U0 k - mu6 k j0)‖`. -/
private lemma norm_D_U0_sub_mu6_le (k : ℕ) (v : FinPlace (E0 k)) (hv : v.resPrime = p)
    (hp3 : 3 < v.resPrime.val) (hdiv : v.resPrime.val ∣ M_val k)
    (σ : E0 k →+* ℂ_[p]) (hσ : ∀ x, ‖σ x‖ = v.abv x)
    (hζ_norm : ‖σ (zeta0 k)‖ = 1) (hU_norm : ‖σ (U0 k)‖ = 1)
    (hδ_norm : ‖σ (delta0 k)‖ = 1) (hsM_le : ‖σ (sM0 k)‖ ≤ 1)
    (h2_norm : ‖(2 : ℂ_[p])‖ = 1) (h6_norm : ‖(6 : ℂ_[p])‖ = 1)
    (hDζ : ‖F.D (σ (zeta0 k))‖ ≤ 1) (j0 : Fin 6)
    (hspec : v.abv (U0 k - mu6 k j0) < 1) :
    ‖F.D (σ (U0 k - mu6 k j0))‖ ≤ (p.val : ℝ) * ‖σ (U0 k - mu6 k j0)‖ := by
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  -- Step 1: `‖F.D (σ sM0)‖ ≤ p * ‖σ sM0‖`
  have hDM : ‖F.D (M_val k : ℂ_[p])‖ ≤ (p.val : ℝ) * ‖(M_val k : ℂ_[p])‖ :=
    norm_D_natCast_dvd_le F (M_val_ne_zero k) (hv ▸ hdiv)
  have hDsM : ‖F.D (σ (sM0 k))‖ ≤ (p.val : ℝ) * ‖σ (sM0 k)‖ := by
    have hpow2 := TwoBand.Height.norm_D_pow_sub_le F 2 (σ (sM0 k))
    have hsq : σ (sM0 k) ^ 2 = (M_val k : ℂ_[p]) := by rw [← map_pow, sM0_sq, map_natCast]
    have hMnorm : ‖(M_val k : ℂ_[p])‖ = ‖σ (sM0 k)‖ ^ 2 := by rw [← hsq, norm_pow]
    rw [hsq, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hpow2
    rw [hMnorm] at hDM
    have h2sM : ‖(2 : ℂ_[p]) * σ (sM0 k) * F.D (σ (sM0 k))‖ ≤
        (p.val : ℝ) * ‖σ (sM0 k)‖ ^ 2 := by
      have hrew : (2 : ℂ_[p]) * σ (sM0 k) * F.D (σ (sM0 k)) =
          F.D (M_val k : ℂ_[p]) - (F.D (M_val k : ℂ_[p]) -
            (2 : ℂ_[p]) * σ (sM0 k) * F.D (σ (sM0 k))) := by ring
      rw [hrew, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDM ?_)
      rw [norm_neg]
      exact hpow2.trans (le_mul_of_one_le_left (sq_nonneg _) hp1)
    rw [norm_mul, norm_mul, h2_norm, one_mul] at h2sM
    have hsM_pos : 0 < ‖σ (sM0 k)‖ :=
      norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (sM0_ne_zero k))
    nlinarith [show (p.val : ℝ) * ‖σ (sM0 k)‖ ^ 2 = ‖σ (sM0 k)‖ * ((p.val : ℝ) * ‖σ (sM0 k)‖) by ring]
  -- Step 2: `‖F.D (σ (-2 * sM0 * delta0))‖ ≤ p * ‖σ sM0‖`
  have hDδ : ‖F.D (σ (delta0 k))‖ ≤ max 1 ((p.val : ℝ) * ‖σ (sM0 k)‖) := by
    have hcast : σ (delta0 k) = (k : ℂ_[p]) + σ (sM0 k) := by simp [delta0]
    rw [hcast]
    refine norm_D_add_le F
      ((TwoBand.Height.norm_natCast_le_one F k).trans (le_max_left _ _))
      (hsM_le.trans (le_max_left _ _))
      ((TwoBand.Height.norm_D_natCast_le_one F k).trans (le_max_left _ _))
      (hDsM.trans (le_max_right _ _))
  have hDneg2δ : ‖F.D (-(2 : ℂ_[p]) * σ (delta0 k))‖ ≤ max 1 ((p.val : ℝ) * ‖σ (sM0 k)‖) := by
    refine norm_D_mul_le_bound F (by rw [norm_neg, h2_norm]) hδ_norm.le (le_max_left _ _) ?_ hDδ
    exact (norm_D_neg_le F h2_norm.le (TwoBand.Height.norm_D_natCast_le_one F 2)).trans (le_max_left _ _)
  have hDrhs : ‖F.D (σ (-2 * sM0 k * delta0 k))‖ ≤ (p.val : ℝ) * ‖σ (sM0 k)‖ := by
    have hrew : σ (-2 * sM0 k * delta0 k) = (-(2 : ℂ_[p]) * σ (delta0 k)) * σ (sM0 k) := by
      simp only [map_mul, map_neg, map_ofNat]; ring
    rw [hrew]
    have hmul := F.D_mul (-(2 : ℂ_[p]) * σ (delta0 k)) (σ (sM0 k))
    have hsplit : F.D ((-(2 : ℂ_[p]) * σ (delta0 k)) * σ (sM0 k)) =
        (F.D ((-(2 : ℂ_[p]) * σ (delta0 k)) * σ (sM0 k)) -
          (-(2 : ℂ_[p]) * σ (delta0 k)) * F.D (σ (sM0 k)) -
          σ (sM0 k) * F.D (-(2 : ℂ_[p]) * σ (delta0 k))) +
        ((-(2 : ℂ_[p]) * σ (delta0 k)) * F.D (σ (sM0 k)) +
          σ (sM0 k) * F.D (-(2 : ℂ_[p]) * σ (delta0 k))) := by ring
    rw [hsplit]
    have hnorm_a : ‖-(2 : ℂ_[p]) * σ (delta0 k)‖ = 1 := by
      rw [norm_mul, norm_neg, h2_norm, hδ_norm, mul_one]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [hnorm_a, one_mul] at hmul
      exact hmul.trans (le_mul_of_one_le_left (norm_nonneg _) hp1)
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, hnorm_a, one_mul]; exact hDsM
      · rw [norm_mul]
        have hle_prod : ‖σ (sM0 k)‖ * ‖F.D (-(2 : ℂ_[p]) * σ (delta0 k))‖ ≤
            ‖σ (sM0 k)‖ * max 1 ((p.val : ℝ) * ‖σ (sM0 k)‖) :=
          mul_le_mul_of_nonneg_left hDneg2δ (norm_nonneg _)
        refine hle_prod.trans ?_
        rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
        refine max_le (by rw [mul_one]; exact le_mul_of_one_le_left (norm_nonneg _) hp1) ?_
        rw [show ‖σ (sM0 k)‖ * ((p.val : ℝ) * ‖σ (sM0 k)‖) =
          ((p.val : ℝ) * ‖σ (sM0 k)‖) * ‖σ (sM0 k)‖ by ring]
        exact mul_le_of_le_one_right (by positivity) hsM_le
  -- Step 3: `y = σ (U0 k - mu6 k j0)` satisfies `‖F.D y‖ ≤ p * ‖y‖`
  set ω : ℂ_[p] := σ (mu6 k j0)
  set y : ℂ_[p] := σ (U0 k - mu6 k j0)
  have hy_norm : ‖y‖ = ‖σ (sM0 k)‖ := by
    rw [hσ, hσ]; exact abv_U0_sub_mu6_eq_sM0 hp3 hspec
  have hy_le : ‖y‖ ≤ 1 := hy_norm.le.trans hsM_le
  have hω_norm : ‖ω‖ = 1 := by
    have h6 : ‖ω‖ ^ 6 = 1 := by
      rw [← norm_pow, ← map_pow, mu6_pow_six, map_one, norm_one]
    have hn := norm_nonneg ω
    have hfac : (‖ω‖ - 1) * (‖ω‖ ^ 5 + ‖ω‖ ^ 4 + ‖ω‖ ^ 3 + ‖ω‖ ^ 2 + ‖ω‖ + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.mp hfac with h0 | hpos
    · exact sub_eq_zero.mp h0
    · exfalso; nlinarith [pow_nonneg hn 5, pow_nonneg hn 4, pow_nonneg hn 3, pow_nonneg hn 2]
  have hDω : ‖F.D ω‖ ≤ 1 := norm_D_mu6_le_one F σ hζ_norm hDζ j0
  have hDω_pow : ∀ m : ℕ, ‖F.D (ω ^ m)‖ ≤ 1 := fun m => by
    induction m with
    | zero => simpa using TwoBand.Height.norm_D_natCast_le_one F 1
    | succ n ih =>
      rw [pow_succ]
      exact norm_D_mul_le_bound F (by rw [norm_pow, hω_norm, one_pow]) hω_norm.le le_rfl ih hDω
  let coeffQ : ℕ → ℂ_[p] := fun m => ((Nat.choose 6 m : ℕ) : ℂ_[p]) * ω ^ (6 - m)
  have hcoeffQ_norm : ∀ m, ‖coeffQ m‖ ≤ 1 := fun m => by
    dsimp [coeffQ]; rw [norm_mul, norm_pow, hω_norm, one_pow, mul_one]
    exact TwoBand.Height.norm_natCast_le_one F _
  have hcoeffQ_D : ∀ m, ‖F.D (coeffQ m)‖ ≤ 1 := fun m => by
    dsimp [coeffQ]
    exact norm_D_mul_le_bound F (TwoBand.Height.norm_natCast_le_one F _)
      (by rw [norm_pow, hω_norm, one_pow]) le_rfl
      (TwoBand.Height.norm_D_natCast_le_one F _) (hDω_pow _)
  have hQ_eq : ∑ m ∈ Finset.Icc 1 6, coeffQ m * y ^ m = σ (-2 * sM0 k * delta0 k) := by
    have hUω : σ (U0 k) = y + ω := by dsimp [y, ω]; rw [map_sub]; ring
    have h6 : (y + ω) ^ 6 - 1 = σ (-2 * sM0 k * delta0 k) := by
      rw [← hUω, ← map_one σ, ← map_pow, ← map_sub, U0_six_sub_one]
    have hω6 : ω ^ 6 = 1 := by dsimp [ω]; rw [← map_pow, mu6_pow_six, map_one]
    rw [← h6, add_pow, Finset.sum_range_succ']
    have h0 : y ^ 0 * ω ^ (6 - 0) * (Nat.choose 6 0 : ℂ_[p]) = 1 := by simp [hω6]
    rw [h0, add_sub_cancel_right]
    have hset : Finset.Icc 1 6 = (Finset.range 6).map ⟨Nat.succ, Nat.succ_injective⟩ := by decide
    rw [hset, Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [coeffQ]; ring
  have hQ_deriv : ∑ m ∈ Finset.Icc 1 6, coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y) =
      6 * σ (U0 k) ^ 5 * F.D y := by
    have hUω : σ (U0 k) = y + ω := by dsimp [y, ω]; rw [map_sub]; ring
    have hset : Finset.Icc 1 6 = (Finset.range 6).map ⟨Nat.succ, Nat.succ_injective⟩ := by decide
    rw [hset, Finset.sum_map, hUω, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm5 : m ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    dsimp [coeffQ]
    have hbin : (Nat.choose 6 (m + 1) * (m + 1) : ℕ) = 6 * Nat.choose 5 m := by
      have := Nat.add_one_mul_choose_eq 5 m
      linarith
    have hbinC : ((Nat.choose 6 (m + 1) : ℂ_[p]) * ((m + 1 : ℕ) : ℂ_[p])) =
        6 * (Nat.choose 5 m : ℂ_[p]) := by exact_mod_cast hbin
    have hsub : 6 - (m + 1) = 5 - m := by omega
    rw [hsub]
    linear_combination (ω ^ (5 - m) * y ^ m * F.D y) * hbinC
  have hQ_err : ‖F.D (σ (-2 * sM0 k * delta0 k)) - 6 * σ (U0 k) ^ 5 * F.D y‖ ≤ ‖y‖ := by
    rw [← hQ_eq, ← hQ_deriv]
    have hsum_err := norm_D_sum_sub_le_of_le F (Finset.Icc 1 6) (fun m => coeffQ m * y ^ m)
      (norm_nonneg y) (fun m hm => by
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [norm_mul, norm_pow]
        calc ‖coeffQ m‖ * ‖y‖ ^ m ≤ 1 * ‖y‖ ^ 1 :=
              mul_le_mul (hcoeffQ_norm m) (pow_le_pow_of_le_one (norm_nonneg y) hy_le hm1)
                (pow_nonneg (norm_nonneg y) m) zero_le_one
          _ = ‖y‖ := by simp)
    have hterm_err : ∀ m ∈ Finset.Icc 1 6,
        ‖F.D (coeffQ m * y ^ m) - coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y)‖ ≤ ‖y‖ := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hpow_le : ‖y‖ ^ m ≤ ‖y‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg y) hy_le hm1
      have hrew : F.D (coeffQ m * y ^ m) - coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y) =
          ((F.D (coeffQ m * y ^ m) - coeffQ m * F.D (y ^ m) - y ^ m * F.D (coeffQ m)) +
           coeffQ m * (F.D (y ^ m) - (m : ℂ_[p]) * y ^ (m - 1) * F.D y)) +
          y ^ m * F.D (coeffQ m) := by ring
      rw [hrew]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · exact (F.D_mul (coeffQ m) (y ^ m)).trans (by
            rw [norm_pow]
            exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg y) m) (hcoeffQ_norm m)).trans hpow_le)
        · rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hcoeffQ_norm m)).trans
            ((TwoBand.Height.norm_D_pow_sub_le F m y).trans hpow_le)
      · rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg y) m) (hcoeffQ_D m)).trans hpow_le
    have hsplit :
        F.D (∑ m ∈ Finset.Icc 1 6, coeffQ m * y ^ m) -
          ∑ m ∈ Finset.Icc 1 6, coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y) =
        (F.D (∑ m ∈ Finset.Icc 1 6, coeffQ m * y ^ m) -
          ∑ m ∈ Finset.Icc 1 6, F.D (coeffQ m * y ^ m)) +
        ∑ m ∈ Finset.Icc 1 6, (F.D (coeffQ m * y ^ m) -
          coeffQ m * ((m : ℂ_[p]) * y ^ (m - 1) * F.D y)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsum_err
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg y) hterm_err))
  have h6U5 : ‖(6 : ℂ_[p]) * σ (U0 k) ^ 5‖ = 1 := by
    rw [norm_mul, h6_norm, norm_pow, hU_norm, one_pow, one_mul]
  have hrew : (6 : ℂ_[p]) * σ (U0 k) ^ 5 * F.D y =
      F.D (σ (-2 * sM0 k * delta0 k)) -
        (F.D (σ (-2 * sM0 k * delta0 k)) - 6 * σ (U0 k) ^ 5 * F.D y) := by ring
  have hle : ‖(6 : ℂ_[p]) * σ (U0 k) ^ 5 * F.D y‖ ≤ (p.val : ℝ) * ‖y‖ := by
    rw [hrew, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rwa [hy_norm]
    · rw [norm_neg]; exact hQ_err.trans (le_mul_of_one_le_left (norm_nonneg y) hp1)
  rwa [norm_mul, h6U5, one_mul] at hle

/-- Case `p > 3, p ∣ M` of `placeD_le_val_D`: covers both `p = 17` (`d = c_{17} - log 17`)
and `p > 3, p ≠ 17, p ∣ M` (`d = -c_p`). -/
private lemma placeD_le_val_D_gt3_dvd (k : ℕ) (v : FinPlace (E0 k)) (hv : v.resPrime = p)
    (hp3 : 3 < v.resPrime.val) (hdiv : v.resPrime.val ∣ M_val k)
    (σ : E0 k →+* ℂ_[p]) (hσ : ∀ x, ‖σ x‖ = v.abv x)
    (hζ_norm : ‖σ (zeta0 k)‖ = 1) (hU_norm : ‖σ (U0 k)‖ = 1)
    (hδ_norm : ‖σ (delta0 k)‖ = 1) (hsM_le : ‖σ (sM0 k)‖ ≤ 1)
    (h2_norm : ‖(2 : ℂ_[p])‖ = 1) (h6_norm : ‖(6 : ℂ_[p])‖ = 1)
    (hDζ : ‖F.D (σ (zeta0 k))‖ ≤ 1) :
    F.D (σ ((placeFlag k v).slope (markP k))) = 0 ∨
      placeD k v ≤ TwoBand.Height.νR (F.D (σ ((placeFlag k v).slope (markP k)))) := by
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_le
  have hcond : 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k := ⟨hp3, hdiv⟩
  set j0 := placeMuIdx hp3 hdiv
  have hspec := placeMuIdx_spec hp3 hdiv
  have hfl : placeFlag k v = flagSix j0 := by unfold placeFlag; rw [dite_eq_left hcond]
  set y : ℂ_[p] := σ (U0 k - mu6 k j0)
  have hy_norm : ‖y‖ = ‖σ (sM0 k)‖ := by
    rw [hσ, hσ]; exact abv_U0_sub_mu6_eq_sM0 hp3 hspec
  have hy_le : ‖y‖ ≤ 1 := hy_norm.le.trans hsM_le
  have hDy : ‖F.D y‖ ≤ (p.val : ℝ) * ‖y‖ :=
    norm_D_U0_sub_mu6_le F k v hv hp3 hdiv σ hσ hζ_norm hU_norm hδ_norm hsM_le
      h2_norm h6_norm hDζ j0 hspec
  have hDc : ‖F.D (σ (crossCoeff6 k j0))‖ ≤ 1 := norm_D_crossCoeff6_le_one F σ hζ_norm hDζ j0
  have hDu : ‖F.D (σ (pivotConst6 k j0))‖ ≤ 1 := norm_D_pivotConst6_le_one F σ hζ_norm hDζ j0
  have hDv : ‖F.D (σ (pivotLin6 k j0))‖ ≤ 1 := norm_D_pivotLin6_le_one F σ hζ_norm hDζ j0
  have hlin_norm : ‖σ (pivotLin6 k j0)‖ ≤ 1 := by
    rw [hσ]; exact (FinPlace.isIntegral_iff _).mp (isIntegral_pivotLin6 k j0) v
  have hc_norm : ‖σ (crossCoeff6 k j0)‖ = 1 := by
    rw [hσ]; exact abv_crossCoeff6_eq_one hp3 j0
  have hu_norm : ‖σ (pivotConst6 k j0)‖ = 1 := by
    rw [hσ]; exact abv_pivotConst6_eq_one hp3 j0
  set A : ℂ_[p] := σ ((flagSix j0).cross (markP k))
  set B : ℂ_[p] := σ ((flagSix j0).pivot (markP k))
  set t : ℂ_[p] := σ ((flagSix j0).slope (markP k))
  obtain ⟨hpiv_v, _, hsl_v⟩ := flagSix_contact_at_place hp3 hspec
  have hB_norm : ‖B‖ = 1 := by rw [hσ]; exact hpiv_v
  have ht_norm : ‖t‖ = ‖y‖ := by rw [hσ, hsl_v, hy_norm, hσ]
  have hy_le_py : ‖y‖ ≤ (p.val : ℝ) * ‖y‖ := le_mul_of_one_le_left (norm_nonneg y) hp1
  have hDA : ‖F.D A‖ ≤ (p.val : ℝ) * ‖y‖ := by
    have hAeq : A = σ (crossCoeff6 k j0) * y := by
      dsimp [A, y]; rw [flagSix_cross_markP, map_mul]
    rw [hAeq]
    exact norm_D_mul_sharp F hc_norm.le hDc hy_le_py hDy
  have hDB : ‖F.D B‖ ≤ max 1 ((p.val : ℝ) * ‖y‖) := by
    have hBeq : B = σ (pivotConst6 k j0) + σ (pivotLin6 k j0) * y := by
      dsimp [B, y]; rw [flagSix_pivot_markP, map_add, map_mul]
    rw [hBeq]
    have hDlin_y : ‖F.D (σ (pivotLin6 k j0) * y)‖ ≤ (p.val : ℝ) * ‖y‖ :=
      norm_D_mul_sharp F hlin_norm hDv hy_le_py hDy
    have hprod_le : ‖σ (pivotLin6 k j0) * y‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg y) hlin_norm).trans hy_le
    exact norm_D_add_le F (hu_norm.le.trans (le_max_left _ _))
      (hprod_le.trans (le_max_left _ _))
      (hDu.trans (le_max_left _ _)) (hDlin_y.trans (le_max_right _ _))
  have hBtA : B * t = A := by
    dsimp [A, B, t]
    rw [← map_mul, UnimodFlag.slope, mul_div_cancel₀ _ (by
      intro h0; rw [h0, map_zero] at hpiv_v; norm_num at hpiv_v)]
  have hDt : ‖F.D t‖ ≤ (p.val : ℝ) * ‖y‖ := by
    have hmul := F.D_mul B t
    rw [hBtA, hB_norm, ht_norm, one_mul] at hmul
    have hrew : B * F.D t = (F.D A - t * F.D B) - (F.D A - B * F.D t - t * F.D B) := by ring
    have hle : ‖B * F.D t‖ ≤ (p.val : ℝ) * ‖y‖ := by
      rw [hrew, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDA ?_)
        rw [norm_neg, norm_mul, ht_norm]
        have hle_p : ‖y‖ * ‖F.D B‖ ≤ ‖y‖ * max 1 ((p.val : ℝ) * ‖y‖) :=
          mul_le_mul_of_nonneg_left hDB (norm_nonneg _)
        refine hle_p.trans ?_
        rw [mul_max_of_nonneg _ _ (norm_nonneg _)]
        refine max_le (by rw [mul_one]; exact hy_le_py) ?_
        rw [show ‖y‖ * ((p.val : ℝ) * ‖y‖) = ((p.val : ℝ) * ‖y‖) * ‖y‖ by ring]
        exact mul_le_of_le_one_right (by positivity) hy_le
      · rw [norm_neg]; exact hmul.trans hy_le_py
    rwa [norm_mul, hB_norm, one_mul] at hle
  rw [hfl]
  have hy_pos : 0 < ‖y‖ := by
    rw [hy_norm]; exact norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr (sM0_ne_zero k))
  have hlog_py : -Real.log ((p.val : ℝ) * ‖y‖) =
      ((padicValNat v.resPrime.val (M_val k) : ℝ) / 2) * Real.log v.resPrime.val -
        Real.log v.resPrime.val := by
    rw [Real.log_mul hp_pos.ne' hy_pos.ne', hy_norm, hσ, abv_sM0,
      Real.log_rpow (by exact_mod_cast v.resPrime.property.pos), hv]
    ring
  refine to_νR_of_norm_D_le F hDt ?_
  rw [hlog_py]
  unfold placeD
  rw [ite_eq_left hcond]
  by_cases h17 : v.resPrime.val = 17
  · rw [ite_eq_left h17, h17]; norm_num
  · rw [ite_eq_right h17]
    have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
    have hord : (1 : ℝ) ≤ (padicValNat v.resPrime.val (M_val k) : ℝ) := by
      exact_mod_cast one_le_padicValNat_of_dvd (M_val_ne_zero k) hdiv
    have hlogp : 0 ≤ Real.log v.resPrime.val :=
      Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le)
    nlinarith

/-- Helper for coordinate-basis slope bound when `max ‖σ(P 0)‖ ‖σ(P 1)‖ = 1`. -/
private lemma norm_D_coordFlag_slope_le {k : ℕ} {v : FinPlace (E0 k)} {σ : E0 k →+* ℂ_[p]}
    (hσ : ∀ x, ‖σ x‖ = v.abv x) {B : ℝ} (hB1 : 1 ≤ B)
    (hP0_le : ‖σ (markP k 0)‖ ≤ 1) (hP1_le : ‖σ (markP k 1)‖ ≤ 1)
    (hmax1 : max ‖σ (markP k 0)‖ ‖σ (markP k 1)‖ = 1)
    (hDP0 : ‖F.D (σ (markP k 0))‖ ≤ B) (hDP1 : ‖F.D (σ (markP k 1))‖ ≤ B)
    (hcond : ¬ (3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k)) :
    ‖F.D (σ ((placeFlag k v).slope (markP k)))‖ ≤ B := by
  unfold placeFlag; rw [dite_eq_right hcond]
  by_cases hle : v.abv (markP k 1) ≤ v.abv (markP k 0)
  · rw [ite_eq_left hle]
    have h0_eq1 : ‖σ (markP k 0)‖ = 1 := by
      rw [← hσ, ← hσ] at hle; rwa [max_eq_left hle] at hmax1
    have ht_le : ‖σ (coordFlag0.slope (markP k))‖ ≤ 1 := by
      have h0 : coordFlag0.pivot (markP k) = markP k 0 := by simp [coordFlag0, UnimodFlag.pivot]
      have h1 : coordFlag0.cross (markP k) = markP k 1 := by simp [coordFlag0, UnimodFlag.cross]
      rw [UnimodFlag.slope, h0, h1, map_div₀, norm_div, h0_eq1, div_one]; exact hP1_le
    have heq : σ (markP k 0) * σ (coordFlag0.slope (markP k)) = σ (markP k 1) := by
      have h0 : coordFlag0.pivot (markP k) = markP k 0 := by simp [coordFlag0, UnimodFlag.pivot]
      have h1 : coordFlag0.cross (markP k) = markP k 1 := by simp [coordFlag0, UnimodFlag.cross]
      rw [UnimodFlag.slope, h0, h1, map_div₀, mul_div_cancel₀ _ (by
        intro h0'; rw [h0', norm_zero] at h0_eq1; norm_num at h0_eq1)]
    have hq := TwoBand.Height.norm_mul_D_quotient_le F h0_eq1.le ht_le heq
    have hrew : σ (markP k 0) * F.D (σ (coordFlag0.slope (markP k))) =
        (σ (markP k 0) * F.D (σ (coordFlag0.slope (markP k))) -
          (F.D (σ (markP k 1)) - σ (coordFlag0.slope (markP k)) * F.D (σ (markP k 0)))) +
        (F.D (σ (markP k 1)) - σ (coordFlag0.slope (markP k)) * F.D (σ (markP k 0))) := by ring
    have hle_mul : ‖σ (markP k 0) * F.D (σ (coordFlag0.slope (markP k)))‖ ≤ B := by
      rw [hrew]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq.trans hB1) ?_)
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDP1 ?_)
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht_le).trans hDP0
    rwa [norm_mul, h0_eq1, one_mul] at hle_mul
  · rw [ite_eq_right hle]
    have hlt : ‖σ (markP k 0)‖ < ‖σ (markP k 1)‖ := by rw [hσ, hσ]; exact not_le.mp hle
    have h1_eq1 : ‖σ (markP k 1)‖ = 1 := by rwa [max_eq_right hlt.le] at hmax1
    have ht_le : ‖σ (coordFlag1.slope (markP k))‖ ≤ 1 := by
      have h0 : coordFlag1.pivot (markP k) = markP k 1 := by simp [coordFlag1, UnimodFlag.pivot]
      have h1 : coordFlag1.cross (markP k) = -markP k 0 := by simp [coordFlag1, UnimodFlag.cross]
      rw [UnimodFlag.slope, h0, h1, map_div₀, map_neg, norm_div, norm_neg, h1_eq1, div_one]
      exact hP0_le
    have heq : σ (markP k 1) * σ (coordFlag1.slope (markP k)) = -σ (markP k 0) := by
      have h0 : coordFlag1.pivot (markP k) = markP k 1 := by simp [coordFlag1, UnimodFlag.pivot]
      have h1 : coordFlag1.cross (markP k) = -markP k 0 := by simp [coordFlag1, UnimodFlag.cross]
      rw [UnimodFlag.slope, h0, h1, map_div₀, map_neg, mul_div_cancel₀ _ (by
        intro h0'; rw [h0', norm_zero] at h1_eq1; norm_num at h1_eq1)]
    have hq := TwoBand.Height.norm_mul_D_quotient_le F h1_eq1.le ht_le heq
    have hDneg0 : ‖F.D (-σ (markP k 0))‖ ≤ B := norm_D_neg_le F (hP0_le.trans hB1) hDP0
    have hrew : σ (markP k 1) * F.D (σ (coordFlag1.slope (markP k))) =
        (σ (markP k 1) * F.D (σ (coordFlag1.slope (markP k))) -
          (F.D (-σ (markP k 0)) - σ (coordFlag1.slope (markP k)) * F.D (σ (markP k 1)))) +
        (F.D (-σ (markP k 0)) - σ (coordFlag1.slope (markP k)) * F.D (σ (markP k 1))) := by ring
    have hle_mul : ‖σ (markP k 1) * F.D (σ (coordFlag1.slope (markP k)))‖ ≤ B := by
      rw [hrew]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq.trans hB1) ?_)
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDneg0 ?_)
      rw [norm_neg, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht_le).trans hDP1
    rwa [norm_mul, h1_eq1, one_mul] at hle_mul

/-- Case `p > 3, p ∤ M` of `placeD_le_val_D` (unramified, `d = 0`). -/
private lemma placeD_le_val_D_gt3_not_dvd (k : ℕ) (v : FinPlace (E0 k))
    (hp3 : 3 < v.resPrime.val) (hdiv : ¬ v.resPrime.val ∣ M_val k)
    (σ : E0 k →+* ℂ_[p]) (hσ : ∀ x, ‖σ x‖ = v.abv x)
    (hi_norm : ‖σ (i0 k)‖ = 1) (hζ_norm : ‖σ (zeta0 k)‖ = 1) (hU_norm : ‖σ (U0 k)‖ = 1)
    (hP0_le : ‖σ (markP k 0)‖ ≤ 1) (hP1_le : ‖σ (markP k 1)‖ ≤ 1)
    (h2_norm : ‖(2 : ℂ_[p])‖ = 1) (h6_norm : ‖(6 : ℂ_[p])‖ = 1)
    (hDi : ‖F.D (σ (i0 k))‖ ≤ 1) (hDζ : ‖F.D (σ (zeta0 k))‖ ≤ 1) :
    F.D (σ ((placeFlag k v).slope (markP k))) = 0 ∨
      placeD k v ≤ TwoBand.Height.νR (F.D (σ ((placeFlag k v).slope (markP k)))) := by
  have hsM_norm : ‖σ (sM0 k)‖ = 1 := by
    rw [hσ, abv_sM0]
    have : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
    rw [padicValNat.eq_zero_of_not_dvd hdiv]; simp
  have hDU : ‖F.D (σ (U0 k))‖ ≤ 1 := by
    have h := norm_D_of_poly_U_i F σ hU_norm hi_norm
      (by rw [norm_mul, h2_norm, one_mul]; exact hDi)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, h6_norm, norm_pow, hU_norm, one_pow,
      hi_norm, hsM_norm, one_mul, one_mul, one_mul, one_mul] at h
    exact h
  have hDP0 : ‖F.D (σ (markP k 0))‖ ≤ 1 := by
    have h1 : σ (markP k 0) = 1 - σ (U0 k) := by simp [markP]
    rw [h1]
    exact norm_D_sub_le_bound F (by simp) hU_norm.le
      (by simpa using TwoBand.Height.norm_D_natCast_le_one F 1) hDU
  have hDP1 : ‖F.D (σ (markP k 1))‖ ≤ 1 := by
    have h1 : σ (markP k 1) = σ (zeta0 k) - σ (zeta0 k) ^ 2 * σ (U0 k) := by simp [markP]
    rw [h1]
    have hDζ2 : ‖F.D (σ (zeta0 k) ^ 2)‖ ≤ 1 := by
      rw [sq]; exact norm_D_mul_le_bound F hζ_norm.le hζ_norm.le le_rfl hDζ hDζ
    have hDprod : ‖F.D (σ (zeta0 k) ^ 2 * σ (U0 k))‖ ≤ 1 :=
      norm_D_mul_le_bound F (by rw [norm_pow, hζ_norm, one_pow]) hU_norm.le le_rfl hDζ2 hDU
    exact norm_D_sub_le_bound F hζ_norm.le
      (by rw [norm_mul, norm_pow, hζ_norm, hU_norm]; norm_num) hDζ hDprod
  have hmax1 : max ‖σ (markP k 0)‖ ‖σ (markP k 1)‖ = 1 := by
    apply le_antisymm (max_le hP0_le hP1_le)
    have hrel : σ (zeta0 k) ^ 2 * σ (markP k 0) - σ (markP k 1) =
        -(σ (zeta0 k - zeta0 k ^ 2)) := by
      simp only [markP, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_one,
        map_mul, map_pow]
      ring
    have h1 : (1 : ℝ) = ‖σ (zeta0 k) ^ 2 * σ (markP k 0) - σ (markP k 1)‖ := by
      rw [hrel, norm_neg, hσ]; exact (abv_pivotConst6_eq_one hp3 0).symm
    rw [h1, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact le_max_left _ _
    · rw [norm_neg]; exact le_max_right _ _
  have hcond : ¬ (3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k) := fun h => hdiv h.2
  have hplaceD0 : placeD k v = 0 := by
    unfold placeD; rw [ite_eq_right hcond, ite_eq_right (by omega)]
  have hDt := norm_D_coordFlag_slope_le F hσ le_rfl hP0_le hP1_le hmax1 hDP0 hDP1 hcond
  rw [hplaceD0]
  exact to_νR_of_norm_D_le F hDt (by simp)

/-- Case `p = 2` of `placeD_le_val_D` (`d = -(3/2) log 2`). -/
private lemma placeD_le_val_D_two (k : ℕ) (v : FinPlace (E0 k)) (hv : v.resPrime = p)
    (hv2 : v.resPrime.val = 2)
    (σ : E0 k →+* ℂ_[p]) (hσ : ∀ x, ‖σ x‖ = v.abv x)
    (hi_norm : ‖σ (i0 k)‖ = 1) (hζ_norm : ‖σ (zeta0 k)‖ = 1) (hU_norm : ‖σ (U0 k)‖ = 1)
    (hP0_le : ‖σ (markP k 0)‖ ≤ 1) (hP1_le : ‖σ (markP k 1)‖ ≤ 1) :
    F.D (σ ((placeFlag k v).slope (markP k))) = 0 ∨
      placeD k v ≤ TwoBand.Height.νR (F.D (σ ((placeFlag k v).slope (markP k)))) := by
  have hp2 : p.val = 2 := by rw [← hv, hv2]
  have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
    OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
  have h2_norm : ‖(2 : ℂ_[p])‖ = (2 : ℝ)⁻¹ := by simpa [hp2] using hnorm_p
  have h3_norm : ‖(3 : ℂ_[p])‖ = 1 := by
    have h : v.abv (3 : E0 k) = 1 := abv_natCast_eq_one_of_not_dvd v (by rw [hv2]; decide)
    simpa [← hσ, map_ofNat] using h
  have h6_norm : ‖(6 : ℂ_[p])‖ = (2 : ℝ)⁻¹ := by
    rw [show (6 : ℂ_[p]) = 2 * 3 by norm_num, norm_mul, h2_norm, h3_norm, mul_one]
  have h2Di : ‖(2 : ℂ_[p]) * F.D (σ (i0 k))‖ ≤ 1 := by
    let Pi : ℤ[X] := Polynomial.X ^ 2 + 1
    have hroot : (Pi.map (Int.castRingHom ℂ_[p])).eval (σ (i0 k)) = 0 := by
      simp [Pi, ← map_pow, i0_sq]
    have hderiv : (Pi.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (i0 k)) = 2 * σ (i0 k) := by
      have hd : Pi.derivative = 2 * Polynomial.X := by dsimp [Pi]; simp [Polynomial.derivative_pow]
      rw [hd]; simp
    have h := TwoBand.Height.norm_deriv_mul_D_le_one_of_int_poly F Pi hi_norm.le hroot
    rw [hderiv, show (2 : ℂ_[p]) * σ (i0 k) * F.D (σ (i0 k)) =
      σ (i0 k) * ((2 : ℂ_[p]) * F.D (σ (i0 k))) by ring, norm_mul, hi_norm, one_mul] at h
    exact h
  have hDζ : ‖F.D (σ (zeta0 k))‖ ≤ 1 := norm_D_zeta0_of_ne_three F σ h3_norm hζ_norm.le
  have hsM_ge : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖σ (sM0 k)‖ := by
    rw [hσ, abv_sM0, hv2]
    have hord : (padicValNat 2 (M_val k) : ℝ) ≤ 1 := by exact_mod_cast padicValNat_2_M_le_one k
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hDU : ‖F.D (σ (U0 k))‖ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
    have h := norm_D_of_poly_U_i F σ hU_norm hi_norm h2Di
    rw [norm_mul, norm_mul, norm_mul, norm_mul, h6_norm, norm_pow, hU_norm, one_pow,
      hi_norm, mul_one, mul_one] at h
    have hden_ge : (2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ)⁻¹ * ‖σ (sM0 k)‖ := by
      have heq : (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [show (-(3 / 2 : ℝ)) = (-1 : ℝ) + (-(1 / 2 : ℝ)) by norm_num,
          Real.rpow_add (by norm_num), Real.rpow_neg_one]
      rw [heq]; exact mul_le_mul_of_nonneg_left hsM_ge (by norm_num)
    have hprod : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * ‖F.D (σ (U0 k))‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_right hden_ge (norm_nonneg _)).trans h
    have hinv : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (2 : ℝ) ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hprod hpos.le]
  have hB2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hDP0 : ‖F.D (σ (markP k 0))‖ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : σ (markP k 0) = 1 - σ (U0 k) := by simp [markP]
    rw [h1]
    exact norm_D_sub_le_bound F (by simpa using hB2_ge1) (hU_norm.le.trans hB2_ge1)
      ((by simpa using TwoBand.Height.norm_D_natCast_le_one F 1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1).trans hB2_ge1) hDU
  have hDP1 : ‖F.D (σ (markP k 1))‖ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : σ (markP k 1) = σ (zeta0 k) - σ (zeta0 k) ^ 2 * σ (U0 k) := by simp [markP]
    rw [h1]
    have hDζ2 : ‖F.D (σ (zeta0 k) ^ 2)‖ ≤ 1 := by
      rw [sq]; exact norm_D_mul_le_bound F hζ_norm.le hζ_norm.le le_rfl hDζ hDζ
    have hDprod : ‖F.D (σ (zeta0 k) ^ 2 * σ (U0 k))‖ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
      norm_D_mul_le_bound F (by rw [norm_pow, hζ_norm, one_pow]) hU_norm.le hB2_ge1
        (hDζ2.trans hB2_ge1) hDU
    exact norm_D_sub_le_bound F (hζ_norm.le.trans hB2_ge1)
      ((by rw [norm_mul, norm_pow, hζ_norm, hU_norm]; norm_num : ‖σ (zeta0 k) ^ 2 * σ (U0 k)‖ ≤ 1).trans hB2_ge1)
      (hDζ.trans hB2_ge1) hDprod
  have hmax1 : max ‖σ (markP k 0)‖ ‖σ (markP k 1)‖ = 1 := by
    apply le_antisymm (max_le hP0_le hP1_le)
    have hrel : σ (zeta0 k) ^ 2 * σ (markP k 0) - σ (markP k 1) =
        -(σ (zeta0 k - zeta0 k ^ 2)) := by
      simp only [markP, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_one,
        map_mul, map_pow]
      ring
    have hzz2 : ‖σ (zeta0 k - zeta0 k ^ 2)‖ = 1 := by
      have hsq : (σ (zeta0 k - zeta0 k ^ 2)) ^ 2 = -(3 : ℂ_[p]) := by
        have hz : (zeta0 k - zeta0 k ^ 2) ^ 2 = -3 := by
          linear_combination zeta0_sq_add k + (zeta0 k - 2) * zeta0_cube k
        rw [← map_pow, hz, map_neg, map_ofNat]
      have hnsq : ‖σ (zeta0 k - zeta0 k ^ 2)‖ ^ 2 = 1 := by
        rw [← norm_pow, hsq, norm_neg, h3_norm]
      nlinarith [norm_nonneg (σ (zeta0 k - zeta0 k ^ 2))]
    have h1 : (1 : ℝ) = ‖σ (zeta0 k) ^ 2 * σ (markP k 0) - σ (markP k 1)‖ := by
      rw [hrel, norm_neg, hzz2]
    rw [h1, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow, hζ_norm, one_pow, one_mul]; exact le_max_left _ _
    · rw [norm_neg]; exact le_max_right _ _
  have hcond : ¬ (3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k) := fun h => by omega
  have hDt := norm_D_coordFlag_slope_le F hσ hB2_ge1 hP0_le hP1_le hmax1 hDP0 hDP1 hcond
  have hplaceD_small : placeD k v = -((3 / 2 : ℝ) * Real.log 2) := by
    unfold placeD; rw [ite_eq_right hcond, ite_eq_left (Or.inl hv2), hv2]; norm_num
  rw [hplaceD_small]
  refine to_νR_of_norm_D_le F hDt ?_
  rw [Real.log_rpow (by norm_num)]

/-- Case `p = 3` of `placeD_le_val_D` (`d = -(3/2) log 3`). -/
private lemma placeD_le_val_D_three (k : ℕ) (v : FinPlace (E0 k)) (hv : v.resPrime = p)
    (hv3 : v.resPrime.val = 3)
    (σ : E0 k →+* ℂ_[p]) (hσ : ∀ x, ‖σ x‖ = v.abv x)
    (hi_norm : ‖σ (i0 k)‖ = 1) (hζ_norm : ‖σ (zeta0 k)‖ = 1) (hU_norm : ‖σ (U0 k)‖ = 1)
    (hδ_norm : ‖σ (delta0 k)‖ = 1) (hP0_le : ‖σ (markP k 0)‖ ≤ 1) (hP1_le : ‖σ (markP k 1)‖ ≤ 1) :
    F.D (σ ((placeFlag k v).slope (markP k))) = 0 ∨
      placeD k v ≤ TwoBand.Height.νR (F.D (σ ((placeFlag k v).slope (markP k)))) := by
  have hp3_eq : p.val = 3 := by rw [← hv, hv3]
  have hnorm_p : ‖(p.val : ℂ_[p])‖ = (p.val : ℝ)⁻¹ :=
    OAI.NumberTheory.Transcendence.Arith.Local.norm_p p.val ℂ_[p]
  have h3_norm : ‖(3 : ℂ_[p])‖ = (3 : ℝ)⁻¹ := by simpa [hp3_eq] using hnorm_p
  have h2_norm : ‖(2 : ℂ_[p])‖ = 1 := by
    have h : v.abv (2 : E0 k) = 1 := abv_natCast_eq_one_of_not_dvd v (by rw [hv3]; decide)
    simpa [← hσ, map_ofNat] using h
  have h6_norm : ‖(6 : ℂ_[p])‖ = (3 : ℝ)⁻¹ := by
    rw [show (6 : ℂ_[p]) = 2 * 3 by norm_num, norm_mul, h2_norm, h3_norm, one_mul]
  have hDi : ‖F.D (σ (i0 k))‖ ≤ 1 := norm_D_i0_of_odd F σ h2_norm hi_norm
  have hsM_norm : ‖σ (sM0 k)‖ = 1 := by
    rw [hσ, abv_sM0, hv3, padicValNat_3_M_eq_zero]; simp
  have hDU : ‖F.D (σ (U0 k))‖ ≤ 3 := by
    have h := norm_D_of_poly_U_i F σ hU_norm hi_norm
      (by rw [norm_mul, h2_norm, one_mul]; exact hDi)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, h6_norm, norm_pow, hU_norm, one_pow,
      hi_norm, hsM_norm, mul_one, mul_one, mul_one] at h
    linarith
  have hDζ : ‖F.D (σ (zeta0 k))‖ ≤ 3 := by
    let Pζ : ℤ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    have hroot : (Pζ.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 k)) = 0 := by
      simp only [Pζ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      have := congrArg σ (zeta0_sq_add k); simpa using this
    have hderiv : (Pζ.derivative.map (Int.castRingHom ℂ_[p])).eval (σ (zeta0 k)) =
        2 * σ (zeta0 k) + 1 := by
      have hd : Pζ.derivative = 2 * Polynomial.X + 1 := by
        dsimp [Pζ]; simp [Polynomial.derivative_pow]
      rw [hd]; simp
    have h := TwoBand.Height.norm_deriv_mul_D_le_one_of_int_poly F Pζ hζ_norm.le hroot
    rw [hderiv, norm_mul] at h
    have hsq : ‖2 * σ (zeta0 k) + 1‖ ^ 2 = (3 : ℝ)⁻¹ := by
      have heq : (2 * σ (zeta0 k) + 1) ^ 2 = -(3 : ℂ_[p]) := by
        have hz := congrArg σ (zeta0_sq_add k); simp only [map_add, map_pow, map_one, map_zero] at hz
        linear_combination 4 * hz
      rw [← norm_pow, heq, norm_neg, h3_norm]
    have hge : (3 : ℝ)⁻¹ ≤ ‖2 * σ (zeta0 k) + 1‖ := by
      have hnn := norm_nonneg (2 * σ (zeta0 k) + 1)
      nlinarith
    nlinarith [norm_nonneg (F.D (σ (zeta0 k)))]
  have hDP0 : ‖F.D (σ (markP k 0))‖ ≤ 3 := by
    have h1 : σ (markP k 0) = 1 - σ (U0 k) := by simp [markP]
    rw [h1]
    exact norm_D_sub_le_bound F (by norm_num) (by linarith)
      ((by simpa using TwoBand.Height.norm_D_natCast_le_one F 1 : ‖F.D (1 : ℂ_[p])‖ ≤ 1).trans (by norm_num)) hDU
  have hDP1 : ‖F.D (σ (markP k 1))‖ ≤ 3 := by
    have h1 : σ (markP k 1) = σ (zeta0 k) - σ (zeta0 k) ^ 2 * σ (U0 k) := by simp [markP]
    rw [h1]
    have hDζ2 : ‖F.D (σ (zeta0 k) ^ 2)‖ ≤ 3 := by
      rw [sq]; exact norm_D_mul_le_bound F hζ_norm.le hζ_norm.le (by norm_num) hDζ hDζ
    have hDprod : ‖F.D (σ (zeta0 k) ^ 2 * σ (U0 k))‖ ≤ 3 :=
      norm_D_mul_le_bound F (by rw [norm_pow, hζ_norm, one_pow]) hU_norm.le (by norm_num) hDζ2 hDU
    exact norm_D_sub_le_bound F (by linarith)
      ((by rw [norm_mul, norm_pow, hζ_norm, hU_norm]; norm_num : ‖σ (zeta0 k) ^ 2 * σ (U0 k)‖ ≤ 1).trans (by norm_num))
      hDζ hDprod
  have hP0_eq1 : ‖σ (markP k 0)‖ = 1 := by
    have hfac : -(markP k 0) * (1 + U0 k + U0 k ^ 2 + U0 k ^ 3 + U0 k ^ 4 + U0 k ^ 5) =
        U0 k ^ 6 - 1 := by simp only [markP, Matrix.cons_val_zero]; ring
    have hq_le : ‖σ (1 + U0 k + U0 k ^ 2 + U0 k ^ 3 + U0 k ^ 4 + U0 k ^ 5)‖ ≤ 1 := by
      rw [hσ]
      have hint : IsIntegral ℤ (1 + U0 k + U0 k ^ 2 + U0 k ^ 3 + U0 k ^ 4 + U0 k ^ 5) :=
        ((((isIntegral_one.add (isIntegral_U0 k)).add ((isIntegral_U0 k).pow 2)).add
          ((isIntegral_U0 k).pow 3)).add ((isIntegral_U0 k).pow 4)).add ((isIntegral_U0 k).pow 5)
      exact (FinPlace.isIntegral_iff _).mp hint v
    have hU6 : ‖σ (U0 k ^ 6 - 1)‖ = 1 := by
      rw [U0_six_sub_one, map_mul, map_mul, map_neg, map_ofNat, norm_mul, norm_mul,
        norm_neg, h2_norm, hsM_norm, hδ_norm, one_mul, one_mul]
    have hm := congrArg (fun z => ‖σ z‖) hfac
    rw [map_mul, map_neg, norm_mul, norm_neg, hU6] at hm
    nlinarith [norm_nonneg (σ (markP k 0)), norm_nonneg (σ (1 + U0 k + U0 k ^ 2 + U0 k ^ 3 + U0 k ^ 4 + U0 k ^ 5))]
  have hmax1 : max ‖σ (markP k 0)‖ ‖σ (markP k 1)‖ = 1 := by
    rw [hP0_eq1]; exact max_eq_left hP1_le
  have hcond : ¬ (3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k) := fun h => by omega
  have hDt := norm_D_coordFlag_slope_le F hσ (by norm_num) hP0_le hP1_le hmax1 hDP0 hDP1 hcond
  have hplaceD_small : placeD k v = -((3 / 2 : ℝ) * Real.log 3) := by
    unfold placeD; rw [ite_eq_right hcond, ite_eq_left (Or.inr hv3), hv3]; norm_num
  rw [hplaceD_small]
  refine to_νR_of_norm_D_le F hDt ?_
  have hlog3_pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  linarith

/-- Unified local Fontaine derivative lower bound at ALL finite places `v` of `E0 k`:
- `p > 3, p ∤ M`: `d = 0` (`‖F.D (σ t_v)‖ ≤ 1`),
- `p = 17`: `d = c_{17} - log 17` (`‖F.D (σ t_v)‖ ≤ 17 * ‖σ t_v‖`),
- `p > 3, p ∣ M, p ≠ 17`: `d = -c_p` (from `‖F.D (σ t_v)‖ ≤ p * ‖σ t_v‖` and `ord_p M ≥ 1`),
- `p = 2`: `d = -(3/2) log 2` (`‖F.D (σ t_v)‖ ≤ 2^{3/2}`),
- `p = 3`: `d = -(3/2) log 3` (`‖F.D (σ t_v)‖ ≤ 3 ≤ 3^{3/2}`). -/
theorem placeD_le_val_D (k : ℕ) (v : FinPlace (E0 k)) (hv : v.resPrime = p)
    (σ : E0 k →+* ℂ_[p]) (hσ : ∀ x, ‖σ x‖ = v.abv x) :
    F.D (σ ((placeFlag k v).slope (markP k))) = 0 ∨
      placeD k v ≤ TwoBand.Height.νR (F.D (σ ((placeFlag k v).slope (markP k)))) := by
  have hi_norm : ‖σ (i0 k)‖ = 1 := by
    rw [hσ]
    have hsq : v.abv (i0 k) ^ 2 = 1 := by rw [← map_pow, i0_sq, v.abv.map_neg, map_one]
    nlinarith [v.abv.nonneg (i0 k)]
  have hζ_norm : ‖σ (zeta0 k)‖ = 1 := by
    rw [hσ]
    have h3 : v.abv (zeta0 k) ^ 3 = 1 := by rw [← map_pow, zeta0_cube, map_one]
    have hn := v.abv.nonneg (zeta0 k)
    have hfac : (v.abv (zeta0 k) - 1) * (v.abv (zeta0 k) ^ 2 + v.abv (zeta0 k) + 1) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.mp hfac with h0 | hpos
    · exact sub_eq_zero.mp h0
    · exfalso; nlinarith
  have hU_norm : ‖σ (U0 k)‖ = 1 := by rw [hσ, abv_U0_eq_one]
  have hδ_norm : ‖σ (delta0 k)‖ = 1 := by rw [hσ, abv_delta0_eq_one]
  have hP0_le : ‖σ (markP k 0)‖ ≤ 1 := by
    rw [hσ]; exact (FinPlace.isIntegral_iff _).mp (isIntegral_one.sub (isIntegral_U0 k)) v
  have hP1_le : ‖σ (markP k 1)‖ ≤ 1 := by
    rw [hσ]
    exact (FinPlace.isIntegral_iff _).mp
      ((isIntegral_zeta0 k).sub (((isIntegral_zeta0 k).pow 2).mul (isIntegral_U0 k))) v
  have hsM_le : ‖σ (sM0 k)‖ ≤ 1 := by
    rw [hσ]; exact (FinPlace.isIntegral_iff _).mp (isIntegral_sM0 k) v
  by_cases hp3 : 3 < v.resPrime.val
  · have h2_norm : ‖(2 : ℂ_[p])‖ = 1 := by
      have h := abv_two_unit_of_gt_three hp3
      simpa [← hσ, map_ofNat] using h
    have h3_norm : ‖(3 : ℂ_[p])‖ = 1 := by
      have h := abv_three_unit_of_gt_three hp3
      simpa [← hσ, map_ofNat] using h
    have h6_norm : ‖(6 : ℂ_[p])‖ = 1 := by
      rw [show (6 : ℂ_[p]) = 2 * 3 by norm_num, norm_mul, h2_norm, h3_norm, one_mul]
    have hDi : ‖F.D (σ (i0 k))‖ ≤ 1 := norm_D_i0_of_odd F σ h2_norm hi_norm
    have hDζ : ‖F.D (σ (zeta0 k))‖ ≤ 1 := norm_D_zeta0_of_ne_three F σ h3_norm hζ_norm.le
    by_cases hdiv : v.resPrime.val ∣ M_val k
    · exact placeD_le_val_D_gt3_dvd F k v hv hp3 hdiv σ hσ hζ_norm hU_norm hδ_norm hsM_le
        h2_norm h6_norm hDζ
    · exact placeD_le_val_D_gt3_not_dvd F k v hp3 hdiv σ hσ hi_norm hζ_norm hU_norm hP0_le hP1_le
        h2_norm h6_norm hDi hDζ
  · have hp_cases : v.resPrime.val = 2 ∨ v.resPrime.val = 3 := by
      have hp2 := v.resPrime.property.two_le; omega
    rcases hp_cases with hv2 | hv3
    · exact placeD_le_val_D_two F k v hv hv2 σ hσ hi_norm hζ_norm hU_norm hP0_le hP1_le
    · exact placeD_le_val_D_three F k v hv hv3 σ hσ hi_norm hζ_norm hU_norm hδ_norm hP0_le hP1_le

/-- Canonical isometric embedding `E0 k →+* ℂ_[v.resPrime]` at any finite place `v`. -/
def placeEmbCp (k : ℕ) (v : FinPlace (E0 k)) : E0 k →+* ℂ_[v.resPrime] :=
  (algebraMap (PadicAlgCl v.resPrime.val) ℂ_[v.resPrime]).comp v.embedding

lemma norm_placeEmbCp (k : ℕ) (v : FinPlace (E0 k)) (x : E0 k) :
    ‖placeEmbCp k v x‖ = v.abv x := by
  unfold placeEmbCp
  rw [RingHom.comp_apply, ← PadicComplex.coe_eq, PadicComplex.norm_extends v.resPrime.val,
    FinPlace.norm_embedding]

end LocalDerivativeBounds

/-! ## Section 5 · Integrated Local Layers, Equation (5), and Numerical Contradiction -/

/-- Splitting `B₁` across `I \ J = [2/5, 4/5) ∪ [3/2, 9/5)` via `D_int`. -/
lemma B₁_split_IJ {c lam : ℝ} (hc : 0 ≤ c) :
    TwoBand.Height.B₁ c (lam * c) (2 / 5) (4 / 5) +
    TwoBand.Height.B₁ c (lam * c) (3 / 2) (9 / 5) =
      (c / 2) * (TwoBand.Height.D_int (2 / 5) (9 / 5) lam -
                 TwoBand.Height.D_int (4 / 5) (3 / 2) lam) := by
  rw [TwoBand.Height.B₁_eq_half_mul_D_int hc, TwoBand.Height.B₁_eq_half_mul_D_int hc]
  have hint_tri : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntervalIntegrable (fun z : ℝ => TwoBand.Height.tri lam z / z ^ 2)
        MeasureTheory.volume a b := fun ha hab => by
    have htri : Continuous (fun z : ℝ => TwoBand.Height.tri lam z) :=
      (continuous_const.mul continuous_id).min
        (continuous_const.sub (continuous_const.mul continuous_id))
    refine (htri.continuousOn.div (continuousOn_pow 2) fun z hz => ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab] at hz
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hz.1).ne'
  have h12 : TwoBand.Height.D_int (2 / 5) (4 / 5) lam + TwoBand.Height.D_int (4 / 5) (3 / 2) lam =
      TwoBand.Height.D_int (2 / 5) (3 / 2) lam :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_tri (by norm_num) (by norm_num)) (hint_tri (by norm_num) (by norm_num))
  have h123 : TwoBand.Height.D_int (2 / 5) (3 / 2) lam + TwoBand.Height.D_int (3 / 2) (9 / 5) lam =
      TwoBand.Height.D_int (2 / 5) (9 / 5) lam :=
    intervalIntegral.integral_add_adjacent_intervals
      (hint_tri (by norm_num) (by norm_num)) (hint_tri (by norm_num) (by norm_num))
  have hsum : TwoBand.Height.D_int (2 / 5) (4 / 5) lam + TwoBand.Height.D_int (3 / 2) (9 / 5) lam =
      TwoBand.Height.D_int (2 / 5) (9 / 5) lam - TwoBand.Height.D_int (4 / 5) (3 / 2) lam := by
    linarith
  rw [← mul_add, hsum]

/-- Integrated two-band local contribution `W_v = B₁([2/5, 4/5)) + B₂([4/5, 3/2)) + B₁([3/2, 9/5))`
at finite place `v` (`oeis-a274721-direct.tex` lines 118–126). -/
def placeW (k : ℕ) (v : FinPlace (E0 k)) : ℝ :=
  TwoBand.Height.B₁ (placeC k v) (placeWeight k v) (2 / 5) (4 / 5) +
  TwoBand.Height.B₂ (placeC k v) (placeD k v) (placeWeight k v) (4 / 5) (3 / 2) +
  TwoBand.Height.B₁ (placeC k v) (placeWeight k v) (3 / 2) (9 / 5)

/-- Net local spectral term `W_v - w_v * hHex(F_v)` at finite place `v`. -/
def placeNet (k : ℕ) (v : FinPlace (E0 k)) : ℝ :=
  placeW k v - placeWeight k v * hHex ((placeFlag k v).alphaK (E0 k))

/-- Direct bridge from `placeW` to the Fontaine isolated-layer integrals in `LocalLayers.lean`
(`lem_E1layers_order1_integral_ge` and `lem_E1layers_order2_integral_ge` at slot `s = 0`). -/
theorem placeW_le_isolated_layer_sum (k : ℕ) (v : FinPlace (E0 k)) (F : Fontaine v.resPrime) :
    placeW k v ≤
      (∫ u in (2 / 5 : ℝ)..(4 / 5),
        TwoBand.Height.realWeightedPivotSum F
          (TwoBand.Height.isolatedMarkSystem F (placeEmbCp k v) 0 1 (by omega)
            ((placeFlag k v).slope (markP k)))
          ![u * placeWeight k v / 2, -(u * placeWeight k v / 2)] / u ^ 2) +
      (∫ u in (4 / 5 : ℝ)..(3 / 2),
        TwoBand.Height.realWeightedPivotSum F
          (TwoBand.Height.isolatedMarkSystem F (placeEmbCp k v) 0 2 (by omega)
            ((placeFlag k v).slope (markP k)))
          ![u * placeWeight k v / 2, -(u * placeWeight k v / 2)] / u ^ 2) +
      (∫ u in (3 / 2 : ℝ)..(9 / 5),
        TwoBand.Height.realWeightedPivotSum F
          (TwoBand.Height.isolatedMarkSystem F (placeEmbCp k v) 0 1 (by omega)
            ((placeFlag k v).slope (markP k)))
          ![u * placeWeight k v / 2, -(u * placeWeight k v / 2)] / u ^ 2) := by
  unfold placeW
  set σ := placeEmbCp k v
  set t := (placeFlag k v).slope (markP k)
  obtain ⟨_, ht_abv, htc⟩ := placeSlope_integral_and_contact k v
  have ht_norm : ‖σ t‖ ≤ 1 := by rw [norm_placeEmbCp]; exact ht_abv
  have hc : σ t = 0 ∨ placeC k v ≤ TwoBand.Height.νR (σ t) := by
    rcases htc with ht0 | hcle
    · exact Or.inl (by dsimp [t]; rw [ht0, map_zero])
    · refine Or.inr ?_
      unfold TwoBand.Height.νR
      rwa [norm_placeEmbCp]
  have hd : F.D (σ t) = 0 ∨ placeD k v ≤ TwoBand.Height.νR (F.D (σ t)) :=
    placeD_le_val_D F k v rfl σ (norm_placeEmbCp k v)
  have h1 := TwoBand.Height.lem_E1layers_order1_integral_ge F σ 0 hc
    (w := placeWeight k v) (a := (2 / 5 : ℝ)) (b := (4 / 5 : ℝ)) (by norm_num) (by norm_num)
  have h2 := TwoBand.Height.lem_E1layers_order2_integral_ge F σ 0 ht_norm hc hd
    (w := placeWeight k v) (a := (4 / 5 : ℝ)) (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h3 := TwoBand.Height.lem_E1layers_order1_integral_ge F σ 0 hc
    (w := placeWeight k v) (a := (3 / 2 : ℝ)) (b := (9 / 5 : ℝ)) (by norm_num) (by norm_num)
  simp only [zpow_zero, one_mul] at h1 h2 h3
  linarith

lemma placeNet_eq_zero_of_unram {k : ℕ} {v : FinPlace (E0 k)}
    (hp3 : 3 < v.resPrime.val) (hndvd : ¬ v.resPrime.val ∣ M_val k) :
    placeNet k v = 0 := by
  have hcond : ¬ (3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k) := fun h => hndvd h.2
  have hc0 : placeC k v = 0 := by unfold placeC; rw [ite_eq_right hcond]
  have hw0 : placeWeight k v = 0 := by unfold placeWeight; rw [ite_eq_right hcond]
  have hd0 : placeD k v = 0 := by unfold placeD; rw [ite_eq_right hcond, ite_eq_right (by omega)]
  unfold placeNet placeW
  rw [hc0, hw0, hd0, TwoBand.Height.B₁_zero_weight le_rfl, TwoBand.Height.B₁_zero_weight le_rfl,
    TwoBand.Height.B₂_zero_weight le_rfl le_rfl]
  ring

lemma hasFiniteSupport_placeNet (k : ℕ) :
    Function.HasFiniteSupport (fun v : FinPlace (E0 k) => v.place.weight * placeNet k v) := by
  let P : Finset ℕ := insert 2 (insert 3 (M_val k).primeFactors)
  let S : Finset (FinPlace (E0 k)) := P.biUnion (fun p => pPlaces (E0 k) p)
  refine S.finite_toSet.subset fun v hv => ?_
  simp only [Function.mem_support, ne_eq] at hv
  have hnet_ne : placeNet k v ≠ 0 := fun h0 => hv (by rw [h0, mul_zero])
  have hmemP : v.resPrime.val ∈ P := by
    by_cases hp3 : 3 < v.resPrime.val
    · have hdvd : v.resPrime.val ∣ M_val k := by
        by_contra hndvd; exact hnet_ne (placeNet_eq_zero_of_unram hp3 hndvd)
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hdvd, M_val_ne_zero k⟩))
    · have hp2 := v.resPrime.property.two_le
      have h23 : v.resPrime.val = 2 ∨ v.resPrime.val = 3 := by omega
      rcases h23 with h2 | h3
      · rw [h2]; exact Finset.mem_insert_self _ _
      · rw [h3]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  simp only [Finset.mem_coe, S, Finset.mem_biUnion, mem_pPlaces]
  exact ⟨v.resPrime.val, hmemP, rfl⟩

/-- Integrated lower bound at `p = 17` (`oeis-a274721-direct.tex` lines 188–190):
`4 * ∑_{v ∣ 17} n_v (W_v - w_v h(F_v)) ≥ 𝒫 * T - 4 * R_J * log 17`. -/
theorem sum_placeNet_17 {n k : ℕ} (hn : 1 ≤ n) (h17 : 17 ^ n ∣ M_val k) :
    TwoBand.Height.P_const * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) -
      4 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) * Real.log 17 ≤
    4 * ∑ v ∈ pPlaces (E0 k) 17, v.place.weight * placeNet k v := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hdvd17 : 17 ∣ M_val k := (dvd_pow_self 17 (by omega)).trans h17
  obtain ⟨hplus, hminus⟩ := sum_weight_classes_eq_half (k := k) (p := 17) (by decide) hdvd17
  set T : ℝ := (padicValNat 17 (M_val k) : ℝ) * Real.log 17
  set c17 : ℝ := T / 2
  have hlog17_nn : 0 ≤ Real.log (17 : ℝ) := Real.log_nonneg (by norm_num)
  have hc17_nn : 0 ≤ c17 := by dsimp [c17, T]; positivity
  have hpt : ∀ v ∈ pPlaces (E0 k) 17,
      (if v.abv (i0 k + (k : E0 k)) < 1 then
          v.place.weight * ((c17 / 2) * (TwoBand.Height.D_int (2 / 5) (9 / 5) 1 +
            TwoBand.Height.D_int (4 / 5) (3 / 2) 1 - TwoBand.Height.h0_const) -
            Real.log 17 * TwoBand.Height.intervalMass (4 / 5) (3 / 2))
        else 0) +
      (if v.abv (i0 k - (k : E0 k)) < 1 then
          v.place.weight * ((c17 / 2) * (TwoBand.Height.D_int (2 / 5) (9 / 5) (3 / 4) +
            TwoBand.Height.D_int (4 / 5) (3 / 2) (3 / 4) - (3 / 4 : ℝ) * TwoBand.Height.h1_const) -
            Real.log 17 * TwoBand.Height.intervalMass (4 / 5) (3 / 2))
        else 0) ≤
      v.place.weight * placeNet k v := by
    intro v hv
    have hv17 : v.resPrime.val = 17 := mem_pPlaces.mp hv
    have hcond : 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k := ⟨by omega, hv17 ▸ hdvd17⟩
    have hspec := placeMuIdx_spec hcond.1 hcond.2
    obtain ⟨hshort, hlong⟩ := mu6_class_iff_i0_add_k hcond.1 hcond.2 hspec
    have hc_eq : placeC k v = c17 := by
      unfold placeC; rw [ite_eq_left hcond, hv17]; dsimp [c17, T]; ring
    have hd_eq : placeD k v = c17 - Real.log 17 := by
      unfold placeD; rw [ite_eq_left hcond, ite_eq_left hv17, hv17]; dsimp [c17, T]; ring
    have hfl : placeFlag k v = flagSix (placeMuIdx hcond.1 hcond.2) := by
      unfold placeFlag; rw [dite_eq_left hcond]
    by_cases h1 : v.abv (i0 k + (k : E0 k)) < 1
    · have hj : (placeMuIdx hcond.1 hcond.2).val < 3 := hshort.mpr h1
      have h2 : ¬ v.abv (i0 k - (k : E0 k)) < 1 := fun hm => absurd (hlong.mpr hm) (by omega)
      rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
      have hw_eq : placeWeight k v = 1 * c17 := by
        unfold placeWeight; rw [ite_eq_left hcond, ite_eq_left hv17, ite_eq_left h1, hv17]
        dsimp [c17, T]; ring
      have hh_eq : hHex ((placeFlag k v).alphaK (E0 k)) = (1 / 2 : ℝ) * TwoBand.Height.h0_const := by
        rw [hfl]; exact hHex_flagSix_short k hj
      unfold placeNet placeW
      rw [hc_eq, hd_eq, hw_eq, hh_eq]
      have hB1 := B₁_split_IJ (lam := 1) hc17_nn
      have hB2 := TwoBand.Height.B₂_ge_mul_D_int_sub (lam := 1) hc17_nn hlog17_nn
        (a := (4 / 5 : ℝ)) (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
      linarith
    · have hj : 3 ≤ (placeMuIdx hcond.1 hcond.2).val := by
        by_contra hlt; exact h1 (hshort.mp (by omega))
      have h2 : v.abv (i0 k - (k : E0 k)) < 1 := hlong.mp hj
      rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
      have hw_eq : placeWeight k v = (3 / 4 : ℝ) * c17 := by
        unfold placeWeight; rw [ite_eq_left hcond, ite_eq_left hv17, ite_eq_right h1, hv17]
        dsimp [c17, T]; ring
      have hh_eq : hHex ((placeFlag k v).alphaK (E0 k)) = (1 / 2 : ℝ) * TwoBand.Height.h1_const := by
        rw [hfl]; exact hHex_flagSix_long k hj
      unfold placeNet placeW
      rw [hc_eq, hd_eq, hw_eq, hh_eq]
      have hB1 := B₁_split_IJ (lam := (3 / 4 : ℝ)) hc17_nn
      have hB2 := TwoBand.Height.B₂_ge_mul_D_int_sub (lam := (3 / 4 : ℝ)) hc17_nn hlog17_nn
        (a := (4 / 5 : ℝ)) (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_mul, ← Finset.sum_mul, hplus, hminus] at hsum
  unfold TwoBand.Height.P_const TwoBand.Height.G_int
  dsimp [c17, T] at hsum ⊢
  linarith

/-- Exact integrated formula at every prime `p > 3, p ≠ 17, p ∣ M_val k`
(`oeis-a274721-direct.tex` lines 192–195):
`4 * ∑_{v ∣ p} n_v (W_v - w_v h(F_v)) = -Q * ord_p(M) * log p`. -/
theorem sum_placeNet_other_M {k p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (hp17 : p ≠ 17) (hdiv : p ∣ M_val k) :
    4 * ∑ v ∈ pPlaces (E0 k) p, v.place.weight * placeNet k v =
      -TwoBand.Height.Q_const * ((padicValNat p (M_val k) : ℝ) * Real.log p) := by
  obtain ⟨hplus, hminus⟩ := sum_weight_classes_eq_half (k := k) (p := p) hp3 hdiv
  set Lp : ℝ := (padicValNat p (M_val k) : ℝ) * Real.log p
  set cp : ℝ := Lp / 2
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hcp_nn : 0 ≤ cp := by dsimp [cp, Lp]; positivity
  have hpt : ∀ v ∈ pPlaces (E0 k) p,
      v.place.weight * placeNet k v =
      (if v.abv (i0 k + (k : E0 k)) < 1 then
          v.place.weight * ((cp / 2) * (TwoBand.Height.D_int (2 / 5) (9 / 5) (3 / 2) -
            TwoBand.Height.D_int (4 / 5) (3 / 2) (3 / 2)) -
            cp * TwoBand.Height.intervalMass (4 / 5) (3 / 2) -
            (3 / 4 : ℝ) * cp * TwoBand.Height.h0_const)
        else 0) +
      (if v.abv (i0 k - (k : E0 k)) < 1 then
          v.place.weight * (-cp * TwoBand.Height.intervalMass (4 / 5) (3 / 2))
        else 0) := by
    intro v hv
    have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
    have hcond : 3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k := ⟨by omega, hvp ▸ hdiv⟩
    have hv17 : v.resPrime.val ≠ 17 := by omega
    have hspec := placeMuIdx_spec hcond.1 hcond.2
    obtain ⟨hshort, hlong⟩ := mu6_class_iff_i0_add_k hcond.1 hcond.2 hspec
    have hc_eq : placeC k v = cp := by
      unfold placeC; rw [ite_eq_left hcond, hvp]; dsimp [cp, Lp]; ring
    have hd_eq : placeD k v = -cp := by
      unfold placeD; rw [ite_eq_left hcond, ite_eq_right hv17, hvp]; dsimp [cp, Lp]; ring
    have hfl : placeFlag k v = flagSix (placeMuIdx hcond.1 hcond.2) := by
      unfold placeFlag; rw [dite_eq_left hcond]
    by_cases h1 : v.abv (i0 k + (k : E0 k)) < 1
    · have hj : (placeMuIdx hcond.1 hcond.2).val < 3 := hshort.mpr h1
      have h2 : ¬ v.abv (i0 k - (k : E0 k)) < 1 := fun hm => absurd (hlong.mpr hm) (by omega)
      rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      congr 1
      have hw_eq : placeWeight k v = (3 / 2 : ℝ) * cp := by
        unfold placeWeight; rw [ite_eq_left hcond, ite_eq_right hv17, ite_eq_left h1, hvp]
        dsimp [cp, Lp]; ring
      have hh_eq : hHex ((placeFlag k v).alphaK (E0 k)) = (1 / 2 : ℝ) * TwoBand.Height.h0_const := by
        rw [hfl]; exact hHex_flagSix_short k hj
      unfold placeNet placeW
      rw [hc_eq, hd_eq, hw_eq, hh_eq]
      have hB1 := B₁_split_IJ (lam := (3 / 2 : ℝ)) hcp_nn
      have hB2 := TwoBand.Height.B₂_eq_neg_mul_R_int (lam := (3 / 2 : ℝ)) hcp_nn (by norm_num)
        (a := (4 / 5 : ℝ)) (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have hj : 3 ≤ (placeMuIdx hcond.1 hcond.2).val := by
        by_contra hlt; exact h1 (hshort.mp (by omega))
      have h2 : v.abv (i0 k - (k : E0 k)) < 1 := hlong.mp hj
      rw [ite_eq_right h1, ite_eq_left h2, zero_add]
      congr 1
      have hw_eq : placeWeight k v = 0 := by
        unfold placeWeight; rw [ite_eq_left hcond, ite_eq_right hv17, ite_eq_right h1]
      unfold placeNet placeW
      rw [hc_eq, hd_eq, hw_eq, TwoBand.Height.B₁_zero_weight hcp_nn,
        TwoBand.Height.B₁_zero_weight hcp_nn,
        TwoBand.Height.B₂_zero_weight hcp_nn (by linarith)]
      ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_mul, ← Finset.sum_mul, hplus, hminus]
  unfold TwoBand.Height.Q_const
  dsimp [cp, Lp]
  ring

/-- Exact integrated contribution at each small prime `p ∈ {2, 3}`:
`4 * ∑_{v ∣ p} n_v (W_v - w_v h(F_v)) = -6 * R_J * log p`. -/
theorem sum_placeNet_small_prime (k : ℕ) {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) :
    4 * ∑ v ∈ pPlaces (E0 k) p, v.place.weight * placeNet k v =
      -6 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) * Real.log p := by
  have hpt : ∀ v ∈ pPlaces (E0 k) p,
      v.place.weight * placeNet k v =
        v.place.weight * (-((3 / 2 : ℝ) * Real.log p) * TwoBand.Height.intervalMass (4 / 5) (3 / 2)) := by
    intro v hv
    have hvp : v.resPrime.val = p := mem_pPlaces.mp hv
    have hcond : ¬ (3 < v.resPrime.val ∧ v.resPrime.val ∣ M_val k) := fun h => by omega
    have hc0 : placeC k v = 0 := by unfold placeC; rw [ite_eq_right hcond]
    have hw0 : placeWeight k v = 0 := by unfold placeWeight; rw [ite_eq_right hcond]
    have hd : placeD k v = -((3 / 2 : ℝ) * Real.log p) := by
      unfold placeD; rw [ite_eq_right hcond, ite_eq_left (hvp.symm ▸ hp), hvp]
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_le)
    unfold placeNet placeW
    rw [hc0, hw0, hd, TwoBand.Height.B₁_zero_weight le_rfl, TwoBand.Height.B₁_zero_weight le_rfl,
      TwoBand.Height.B₂_zero_weight le_rfl (by linarith)]
    ring
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul, sum_weight_pPlaces]
  ring

theorem sum_placeNet_two_three (k : ℕ) :
    4 * ((∑ v ∈ pPlaces (E0 k) 2, v.place.weight * placeNet k v) +
         (∑ v ∈ pPlaces (E0 k) 3, v.place.weight * placeNet k v)) =
      -6 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) * Real.log 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 := sum_placeNet_small_prime k (p := 2) (Or.inl rfl)
  have h3 := sum_placeNet_small_prime k (p := 3) (Or.inr rfl)
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  push_cast at h2 h3
  rw [h6]; linarith

/-- Unique prime factorization in logarithmic form: `log(M) = ∑_{p ∣ M} ord_p(M) log p`. -/
lemma log_M_val_eq_sum_primeFactors (k : ℕ) :
    Real.log (M_val k : ℝ) =
      ∑ p ∈ (M_val k).primeFactors, (padicValNat p (M_val k) : ℝ) * Real.log p := by
  have hfac := Nat.prod_factorization_pow_eq_self (M_val_ne_zero k)
  have hprod_nat : ∏ p ∈ (M_val k).primeFactors, p ^ (padicValNat p (M_val k)) = M_val k := by
    calc ∏ p ∈ (M_val k).primeFactors, p ^ (padicValNat p (M_val k))
        = ∏ p ∈ (M_val k).factorization.support, p ^ ((M_val k).factorization p) := by
            rw [Nat.support_factorization]
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [Nat.factorization_def (M_val k) (Nat.prime_of_mem_primeFactors hp)]
      _ = M_val k := hfac
  have hprod_real : (M_val k : ℝ) =
      ∏ p ∈ (M_val k).primeFactors, (p : ℝ) ^ (padicValNat p (M_val k)) := by
    exact_mod_cast hprod_nat.symm
  rw [hprod_real, Real.log_prod (fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow]

/-- Global integrated LHS lower bound (`oeis-a274721-direct.tex` lines 183–196):
summing `4 * n_v * (W_v - w_v h(F_v))` over ALL finite places `v : FinPlace (E0 k)`. -/
theorem four_mul_sum_placeNet_ge {n k : ℕ} (hn : 1 ≤ n) (h17 : 17 ^ n ∣ M_val k) :
    (TwoBand.Height.P_const + TwoBand.Height.Q_const) *
        ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) -
      TwoBand.Height.Q_const * Real.log (M_val k : ℝ) -
      4 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) * Real.log 17 -
      6 * TwoBand.Height.intervalMass (4 / 5) (3 / 2) * Real.log 6 ≤
    4 * ∑ᶠ v : FinPlace (E0 k), v.place.weight * placeNet k v := by
  have hp17_prime : Nat.Prime 17 := by decide
  have hdvd17 : 17 ∣ M_val k := (dvd_pow_self 17 (by omega)).trans h17
  have h17_mem : 17 ∈ (M_val k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp17_prime, hdvd17, M_val_ne_zero k⟩
  have h3_not_mem : 3 ∉ (M_val k).primeFactors := by
    intro h3
    have hd3 : 3 ∣ M_val k := Nat.dvd_of_mem_primeFactors h3
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h1 := one_le_padicValNat_of_dvd (M_val_ne_zero k) hd3
    rw [padicValNat_3_M_eq_zero] at h1; omega
  let P_other : Finset ℕ := ((M_val k).primeFactors.erase 2).erase 17
  let P_all : Finset ℕ := insert 2 (insert 3 (insert 17 P_other))
  have hP_all_eq : P_all = insert 2 (insert 3 (M_val k).primeFactors) := by
    ext p
    simp only [P_all, P_other, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | rfl | ⟨_, _, hp⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr h17_mem)
      · exact Or.inr (Or.inr hp)
    · rintro (rfl | rfl | hp)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · by_cases h2 : p = 2
        · exact Or.inl h2
        · by_cases h17' : p = 17
          · exact Or.inr (Or.inr (Or.inl h17'))
          · exact Or.inr (Or.inr (Or.inr ⟨h17', h2, hp⟩))
  let S_fin : Finset (FinPlace (E0 k)) := P_all.biUnion (fun p => pPlaces (E0 k) p)
  have hsupp_sub : Function.support (fun v : FinPlace (E0 k) => v.place.weight * placeNet k v) ⊆ S_fin := by
    intro v hv
    simp only [Function.mem_support, ne_eq] at hv
    have hnet_ne : placeNet k v ≠ 0 := fun h0 => hv (by rw [h0, mul_zero])
    have hmemP : v.resPrime.val ∈ P_all := by
      rw [hP_all_eq]
      by_cases hp3 : 3 < v.resPrime.val
      · have hdvd : v.resPrime.val ∣ M_val k := by
          by_contra hndvd; exact hnet_ne (placeNet_eq_zero_of_unram hp3 hndvd)
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Nat.mem_primeFactors.mpr ⟨v.resPrime.property, hdvd, M_val_ne_zero k⟩))
      · have hp2 := v.resPrime.property.two_le
        have h23 : v.resPrime.val = 2 ∨ v.resPrime.val = 3 := by omega
        rcases h23 with h2 | h3
        · rw [h2]; exact Finset.mem_insert_self _ _
        · rw [h3]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [Finset.mem_coe, S_fin, Finset.mem_biUnion, mem_pPlaces]
    exact ⟨v.resPrime.val, hmemP, rfl⟩
  have hdisj : Set.PairwiseDisjoint (P_all : Set ℕ) (fun p => pPlaces (E0 k) p) := by
    intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne ((mem_pPlaces.mp hv1).symm.trans (mem_pPlaces.mp hv2))
  have hfinsum_eq : (∑ᶠ v : FinPlace (E0 k), v.place.weight * placeNet k v) =
      (∑ v ∈ pPlaces (E0 k) 2, v.place.weight * placeNet k v) +
      (∑ v ∈ pPlaces (E0 k) 3, v.place.weight * placeNet k v) +
      (∑ v ∈ pPlaces (E0 k) 17, v.place.weight * placeNet k v) +
      ∑ p ∈ P_other, ∑ v ∈ pPlaces (E0 k) p, v.place.weight * placeNet k v := by
    rw [finsum_eq_sum_of_support_subset _ hsupp_sub, Finset.sum_biUnion hdisj]
    have h2_nmem : 2 ∉ insert 3 (insert 17 P_other) := by simp [P_other]
    have h3_nmem : 3 ∉ insert 17 P_other := by simp [P_other, h3_not_mem]
    have h17_nmem : 17 ∉ P_other := by simp [P_other]
    dsimp [P_all]
    rw [Finset.sum_insert h2_nmem, Finset.sum_insert h3_nmem, Finset.sum_insert h17_nmem]
    ring
  -- Evaluate the `P_other` sum via `sum_placeNet_other_M`!
  have hother_eq : 4 * ∑ p ∈ P_other, ∑ v ∈ pPlaces (E0 k) p, v.place.weight * placeNet k v =
      -TwoBand.Height.Q_const *
        ∑ p ∈ P_other, (padicValNat p (M_val k) : ℝ) * Real.log p := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_mem : p ∈ (M_val k).primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have hp_ne17 : p ≠ 17 := (Finset.mem_erase.mp hp).1
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    have hp_ne3 : p ≠ 3 := fun h3 => h3_not_mem (h3 ▸ hp_mem)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp3 : 3 < p := by have := hp_prime.two_le; omega
    have hdvd : p ∣ M_val k := Nat.dvd_of_mem_primeFactors hp_mem
    exact sum_placeNet_other_M hp3 hp_ne17 hdvd
  -- Bound `∑ p ∈ P_other, ord_p(M) * log p ≤ log M - ord_17(M) * log 17`!
  have hother_log_le :
      (∑ p ∈ P_other, (padicValNat p (M_val k) : ℝ) * Real.log p) ≤
        Real.log (M_val k : ℝ) - (padicValNat 17 (M_val k) : ℝ) * Real.log 17 := by
    have hsub : P_other ⊆ (M_val k).primeFactors.erase 17 := fun p hp => by
      simp only [P_other, Finset.mem_erase] at hp ⊢
      exact ⟨hp.1, hp.2.2⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun p => (padicValNat p (M_val k) : ℝ) * Real.log p) hsub fun p hp _ => by
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
      positivity
    have hsplit : ∑ p ∈ (M_val k).primeFactors, (padicValNat p (M_val k) : ℝ) * Real.log p =
        (padicValNat 17 (M_val k) : ℝ) * Real.log 17 +
        ∑ p ∈ (M_val k).primeFactors.erase 17, (padicValNat p (M_val k) : ℝ) * Real.log p := by
      rw [← Finset.add_sum_erase _ _ h17_mem]; norm_num
    rw [log_M_val_eq_sum_primeFactors k, hsplit]
    linarith
  have hother_ge :
      -TwoBand.Height.Q_const *
        (Real.log (M_val k : ℝ) - (padicValNat 17 (M_val k) : ℝ) * Real.log 17) ≤
      4 * ∑ p ∈ P_other, ∑ v ∈ pPlaces (E0 k) p, v.place.weight * placeNet k v := by
    rw [hother_eq]
    have hQ := TwoBand.Height.Q_const_pos
    nlinarith
  have h17_ge := sum_placeNet_17 hn h17
  have h23_eq := sum_placeNet_two_three k
  rw [hfinsum_eq]
  linarith

lemma one_le_k_of_dvd_17 {n k : ℕ} (hn : 1 ≤ n) (h17 : 17 ^ n ∣ M_val k) : 1 ≤ k := by
  by_contra h0
  have hk0 : k = 0 := by omega
  have hd : 17 ∣ M_val 0 := hk0 ▸ (dvd_pow_self 17 (by omega)).trans h17
  revert hd; unfold M_val; decide

/-- Equation (5) (`(𝒫 + Q) T ≤ (Q + R / 3) H + 100`) from any valid two-band spectral inequality
with error budget `E_err ≤ 60` (`oeis-a274721-direct.tex` equation (5)). -/
theorem eq5_of_general_spectral_ineq {n k : ℕ} (hn : 1 ≤ n) (h17 : 17 ^ n ∣ M_val k)
    {G : FinPlace (E0 k) → ℝ}
    (hG_supp : Function.HasFiniteSupport
      (fun v : FinPlace (E0 k) =>
        v.place.weight * (G v - placeWeight k v * hHex ((placeFlag k v).alphaK (E0 k)))))
    (hG_ge : ∀ v : FinPlace (E0 k), placeW k v ≤ G v)
    {E_err : ℝ} (hE : E_err ≤ 60)
    (hineq : 4 * ∑ᶠ v : FinPlace (E0 k),
        v.place.weight * (G v - placeWeight k v * hHex ((placeFlag k v).alphaK (E0 k))) ≤
      4 * (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) *
        hHex (markP k) + E_err) :
    (TwoBand.Height.P_const + TwoBand.Height.Q_const) *
        ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) ≤
      (TwoBand.Height.Q_const +
        (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) / 3) *
        Real.log (M_val k : ℝ) + 100 := by
  have hk1 : 1 ≤ k := one_le_k_of_dvd_17 hn h17
  have hmono : (∑ᶠ v : FinPlace (E0 k), v.place.weight * placeNet k v) ≤
      ∑ᶠ v : FinPlace (E0 k),
        v.place.weight * (G v - placeWeight k v * hHex ((placeFlag k v).alphaK (E0 k))) := by
    refine finsum_le_finsum (hasFiniteSupport_placeNet k) hG_supp fun v => ?_
    refine mul_le_mul_of_nonneg_left ?_ v.place.weight_pos.le
    unfold placeNet; linarith [hG_ge v]
  have hlhs := four_mul_sum_placeNet_ge hn h17
  have hhP := hHex_markP_le hk1
  have hR_pos : 0 < TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2) := by
    rw [TwoBand.Height.R_total_val]; norm_num
  have h4R_hP :
      4 * (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) *
        hHex (markP k) ≤
      ((TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) / 3) *
        Real.log (M_val k : ℝ) +
      8 * (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hhP (by linarith :
      0 ≤ 4 * (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)))
    linarith
  linarith [cost_17_lt_eight, cost_small_primes_lt_eight, height_const_lt_24]

/-- Certified real-logarithm inequality `1880 T ≤ 1647 H + 100000` (matching
`TwoBand.A274721.RealSpectralHeightBound17`) from any valid two-band spectral inequality
with error budget `E_err ≤ 60`. -/
theorem real_spectral_bound_of_general_ineq {n k : ℕ} (hn : 1 ≤ n) (h17 : 17 ^ n ∣ M_val k)
    {G : FinPlace (E0 k) → ℝ}
    (hG_supp : Function.HasFiniteSupport
      (fun v : FinPlace (E0 k) =>
        v.place.weight * (G v - placeWeight k v * hHex ((placeFlag k v).alphaK (E0 k)))))
    (hG_ge : ∀ v : FinPlace (E0 k), placeW k v ≤ G v)
    {E_err : ℝ} (hE : E_err ≤ 60)
    (hineq : 4 * ∑ᶠ v : FinPlace (E0 k),
        v.place.weight * (G v - placeWeight k v * hHex ((placeFlag k v).alphaK (E0 k))) ≤
      4 * (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) *
        hHex (markP k) + E_err) :
    1880 * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) ≤
      1647 * Real.log (M_val k : ℝ) + 100000 := by
  have heq5 := eq5_of_general_spectral_ineq hn h17 hG_supp hG_ge hE hineq
  have hT_nn : 0 ≤ (padicValNat 17 (M_val k) : ℝ) * Real.log 17 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hH_nn : 0 ≤ Real.log (M_val k : ℝ) :=
    Real.log_nonneg (by exact_mod_cast M_val_pos k)
  have hPQ := TwoBand.Height.P_const_add_Q_const_gt
  have hQR := TwoBand.Height.Q_const_add_R_div_3_lt
  have h1 : (1880 / 1000 : ℝ) * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) ≤
      (TwoBand.Height.P_const + TwoBand.Height.Q_const) *
        ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) :=
    mul_le_mul_of_nonneg_right hPQ.le hT_nn
  have h2 : (TwoBand.Height.Q_const +
        (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) / 3) *
        Real.log (M_val k : ℝ) ≤
      (1647 / 1000 : ℝ) * Real.log (M_val k : ℝ) :=
    mul_le_mul_of_nonneg_right hQR.le hH_nn
  linarith

/-- Certified real-logarithm inequality `1880 T ≤ 1647 H + 100000` directly from
equation (3) of `oeis-a274721-direct.tex`. -/
theorem real_spectral_bound_of_ineq {n k N : ℕ} (hn : 1 ≤ n) (h17 : 17 ^ n ∣ M_val k)
    (hN : 2 ≤ N)
    (hineq : ∑ᶠ v : FinPlace (E0 k), v.place.weight * placeNet k v ≤
      (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) *
        hHex (markP k) +
      (1 / 2 : ℝ) * (C_P_diag + D_P_max) +
      (1 / 2 : ℝ) * (Cp0_a ⟨2, Nat.prime_two⟩ N + Cp0_a ⟨3, Nat.prime_three⟩ N)) :
    1880 * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) ≤
      1647 * Real.log (M_val k : ℝ) + 100000 := by
  refine real_spectral_bound_of_general_ineq hn h17 (G := placeW k) (hasFiniteSupport_placeNet k)
    (fun _ => le_rfl)
    (E_err := 2 * (C_P_diag + D_P_max) +
      2 * (Cp0_a ⟨2, Nat.prime_two⟩ N + Cp0_a ⟨3, Nat.prime_three⟩ N))
    (by linarith [two_mul_CP_add_DP_lt_18, two_mul_Cp0_sum_lt_ten hN])
    (by change 4 * ∑ᶠ v : FinPlace (E0 k), v.place.weight * placeNet k v ≤ _; linarith)

/-- Direct numerical contradiction from `1880 T ≤ 1647 H + 100000` for `n ≥ 6000`,
`k < 5^n`, `17^n ∣ k² + 1` (`oeis-a274721-direct.tex` lines 212–217). -/
theorem contradiction_of_real_spectral_bound {n k : ℕ}
    (hn : 6000 ≤ n) (hk5 : k < 5 ^ n) (h17 : 17 ^ n ∣ M_val k)
    (hbound : 1880 * ((padicValNat 17 (M_val k) : ℝ) * Real.log 17) ≤
      1647 * Real.log (M_val k : ℝ) + 100000) : False := by
  have h22 := ratio_22H_lt_25T hn hk5 h17
  have hT := T_gt_12000 hn h17
  linarith

/-- Final numerical contradiction from any valid two-band spectral inequality with
error budget `E_err ≤ 60`. -/
theorem contradiction_of_general_spectral_ineq {n k : ℕ}
    (hn : 6000 ≤ n) (hk5 : k < 5 ^ n) (h17 : 17 ^ n ∣ M_val k)
    {G : FinPlace (E0 k) → ℝ}
    (hG_supp : Function.HasFiniteSupport
      (fun v : FinPlace (E0 k) =>
        v.place.weight * (G v - placeWeight k v * hHex ((placeFlag k v).alphaK (E0 k)))))
    (hG_ge : ∀ v : FinPlace (E0 k), placeW k v ≤ G v)
    {E_err : ℝ} (hE : E_err ≤ 60)
    (hineq : 4 * ∑ᶠ v : FinPlace (E0 k),
        v.place.weight * (G v - placeWeight k v * hHex ((placeFlag k v).alphaK (E0 k))) ≤
      4 * (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) *
        hHex (markP k) + E_err) : False :=
  contradiction_of_real_spectral_bound hn hk5 h17
    (real_spectral_bound_of_general_ineq (by omega) h17 hG_supp hG_ge hE hineq)

/-- Final numerical contradiction directly from equation (3) of `oeis-a274721-direct.tex`. -/
theorem contradiction_of_spectral_ineq {n k N : ℕ}
    (hn : 6000 ≤ n) (hk5 : k < 5 ^ n) (h17 : 17 ^ n ∣ M_val k) (hN : 2 ≤ N)
    (hineq : ∑ᶠ v : FinPlace (E0 k), v.place.weight * placeNet k v ≤
      (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) *
        hHex (markP k) +
      (1 / 2 : ℝ) * (C_P_diag + D_P_max) +
      (1 / 2 : ℝ) * (Cp0_a ⟨2, Nat.prime_two⟩ N + Cp0_a ⟨3, Nat.prime_three⟩ N)) : False :=
  contradiction_of_real_spectral_bound hn hk5 h17
    (real_spectral_bound_of_ineq (by omega) h17 hN hineq)

/-- Direct constructor of `TwoBand.A274721.RealSpectralHeightBound17` (from `DirectEndgame.lean`)
given any valid two-band spectral inequality with error budget `E_err ≤ 60`. -/
theorem realSpectralHeightBound17_of_general_spectral_ineq
    (hspec : ∀ n k : ℕ, 6000 ≤ n → k < 5 ^ n → 17 ^ n ∣ M_val k →
      ∃ (G : FinPlace (E0 k) → ℝ) (E_err : ℝ),
        Function.HasFiniteSupport (fun v : FinPlace (E0 k) =>
          v.place.weight * (G v - placeWeight k v * hHex ((placeFlag k v).alphaK (E0 k)))) ∧
        (∀ v : FinPlace (E0 k), placeW k v ≤ G v) ∧
        E_err ≤ 60 ∧
        4 * ∑ᶠ v : FinPlace (E0 k),
            v.place.weight * (G v - placeWeight k v * hHex ((placeFlag k v).alphaK (E0 k))) ≤
          4 * (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) *
            hHex (markP k) + E_err) :
    TwoBand.A274721.RealSpectralHeightBound17 := by
  intro n k hn hk5 h17
  have h17' : 17 ^ n ∣ M_val k := h17
  obtain ⟨G, E_err, hsupp, hge, hE, hineq⟩ := hspec n k hn hk5 h17'
  have hb := real_spectral_bound_of_general_ineq (by omega) h17' hsupp hge hE hineq
  simpa [M_val] using hb

/-- Direct constructor of `TwoBand.A274721.RealSpectralHeightBound17` from equation (3). -/
theorem realSpectralHeightBound17_of_spectral_ineq
    (hspec : ∀ n k : ℕ, 6000 ≤ n → k < 5 ^ n → 17 ^ n ∣ M_val k →
      ∃ N : ℕ, 2 ≤ N ∧
        ∑ᶠ v : FinPlace (E0 k), v.place.weight * placeNet k v ≤
          (TwoBand.Height.intervalMass (2 / 5) (9 / 5) + TwoBand.Height.intervalMass (4 / 5) (3 / 2)) *
            hHex (markP k) +
          (1 / 2 : ℝ) * (C_P_diag + D_P_max) +
          (1 / 2 : ℝ) * (Cp0_a ⟨2, Nat.prime_two⟩ N + Cp0_a ⟨3, Nat.prime_three⟩ N)) :
    TwoBand.A274721.RealSpectralHeightBound17 := by
  intro n k hn hk5 h17
  have h17' : 17 ^ n ∣ M_val k := h17
  obtain ⟨N, hN, hineq⟩ := hspec n k hn hk5 h17'
  have hb := real_spectral_bound_of_ineq (by omega) h17' hN hineq
  simpa [M_val] using hb

end TwoBand.A274721
