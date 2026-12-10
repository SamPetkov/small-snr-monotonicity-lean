import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Real

/-!
# Small-SNR no-outlier regime and monotonicity in SNR

Self-contained Lean 4 formalization of counterexamples to the sub-questions of
`solveall:small-snr-no-outlier-regime-and-monotonicity-in-snr`
(Ben Arous, Gheissari, Huang, Jagannath, arXiv:2502.15655 / *Ann. Stat.* 54(4), 2026).

All analytical foundations (`Cx`, `rexp`, `psdSqrt`, Darboux/improper Riemann integration,
multivariate Gaussian expectation, cumulative distribution functions `ProbLaw`, Cauchy
rectangle theorem, Helly selection, and Stieltjes inversion) are built from first principles
on top of the core verified Mathlib modules with zero `sorry` and zero custom axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
open scoped BigOperators Matrix

namespace SolveAll.SmallSNRMonotonicity

/-! ## Section 1: Self-Contained Complex Numbers `Cx` -/

section ComplexNumbers

/-- Complex numbers represented explicitly by real and imaginary parts. -/
@[ext]
structure Cx where
  re : ℝ
  im : ℝ

namespace Cx

def ofReal (r : ℝ) : Cx := ⟨r, 0⟩
def I : Cx := ⟨0, 1⟩
def conj (z : Cx) : Cx := ⟨z.re, -z.im⟩
def normSq (z : Cx) : ℝ := z.re ^ 2 + z.im ^ 2
noncomputable def abs (z : Cx) : ℝ := Real.sqrt (normSq z)

instance : Zero Cx := ⟨⟨0, 0⟩⟩
instance : One Cx := ⟨⟨1, 0⟩⟩
instance : Add Cx := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg Cx := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub Cx := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul Cx := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
noncomputable instance : Inv Cx := ⟨fun z => ⟨z.re / normSq z, -z.im / normSq z⟩⟩
noncomputable instance : Div Cx := ⟨fun z w => z * w⁻¹⟩

@[simp] lemma zero_re : (0 : Cx).re = 0 := rfl
@[simp] lemma zero_im : (0 : Cx).im = 0 := rfl
@[simp] lemma one_re : (1 : Cx).re = 1 := rfl
@[simp] lemma one_im : (1 : Cx).im = 0 := rfl
@[simp] lemma ofReal_re (r : ℝ) : (ofReal r).re = r := rfl
@[simp] lemma ofReal_im (r : ℝ) : (ofReal r).im = 0 := rfl
@[simp] lemma I_re : I.re = 0 := rfl
@[simp] lemma I_im : I.im = 1 := rfl
@[simp] lemma conj_re (z : Cx) : z.conj.re = z.re := rfl
@[simp] lemma conj_im (z : Cx) : z.conj.im = -z.im := rfl
@[simp] lemma add_re (z w : Cx) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : Cx) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re (z : Cx) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : Cx) : (-z).im = -z.im := rfl
@[simp] lemma sub_re (z w : Cx) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : Cx) : (z - w).im = z.im - w.im := rfl
@[simp] lemma mul_re (z w : Cx) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma mul_im (z w : Cx) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] lemma inv_re (z : Cx) : (z⁻¹).re = z.re / normSq z := rfl
@[simp] lemma inv_im (z : Cx) : (z⁻¹).im = -z.im / normSq z := rfl

lemma normSq_nonneg (z : Cx) : 0 ≤ normSq z := by unfold normSq; positivity

lemma normSq_eq_zero {z : Cx} : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    ext
    · simp only [zero_re]; nlinarith [sq_nonneg z.re, sq_nonneg z.im, show z.re ^ 2 + z.im ^ 2 = 0 from h]
    · simp only [zero_im]; nlinarith [sq_nonneg z.re, sq_nonneg z.im, show z.re ^ 2 + z.im ^ 2 = 0 from h]
  · rintro rfl; simp [normSq]

lemma normSq_pos {z : Cx} (hz : z ≠ 0) : 0 < normSq z :=
  lt_of_le_of_ne (normSq_nonneg z) (Ne.symm (mt normSq_eq_zero.mp hz))

lemma abs_nonneg (z : Cx) : 0 ≤ abs z := Real.sqrt_nonneg _

lemma abs_sq (z : Cx) : abs z ^ 2 = normSq z := Real.sq_sqrt (normSq_nonneg z)

lemma abs_pos {z : Cx} (hz : z ≠ 0) : 0 < abs z := Real.sqrt_pos.mpr (normSq_pos hz)

lemma abs_eq_zero {z : Cx} : abs z = 0 ↔ z = 0 := by
  rw [abs, Real.sqrt_eq_zero (normSq_nonneg z), normSq_eq_zero]

lemma normSq_mul (z w : Cx) : normSq (z * w) = normSq z * normSq w := by
  simp only [normSq, mul_re, mul_im]; ring

lemma abs_mul (z w : Cx) : abs (z * w) = abs z * abs w := by
  rw [abs, normSq_mul, Real.sqrt_mul (normSq_nonneg z)]; rfl

lemma abs_ofReal (r : ℝ) : abs (ofReal r) = |r| := by
  simp [abs, normSq, Real.sqrt_sq_eq_abs]

lemma abs_neg (z : Cx) : abs (-z) = abs z := by
  simp [abs, normSq]

lemma abs_conj (z : Cx) : abs z.conj = abs z := by
  simp [abs, normSq]

lemma abs_re_le (z : Cx) : |z.re| ≤ abs z := by
  rw [← Real.sqrt_sq_eq_abs, abs]
  exact Real.sqrt_le_sqrt (by unfold normSq; linarith [sq_nonneg z.im])

lemma abs_im_le (z : Cx) : |z.im| ≤ abs z := by
  rw [← Real.sqrt_sq_eq_abs, abs]
  exact Real.sqrt_le_sqrt (by unfold normSq; linarith [sq_nonneg z.re])

lemma abs_add_le (z w : Cx) : abs (z + w) ≤ abs z + abs w := by
  have h1 : normSq (z + w) ≤ (abs z + abs w) ^ 2 := by
    have hcs : z.re * w.re + z.im * w.im ≤ abs z * abs w := by
      have hsq : (z.re * w.re + z.im * w.im) ^ 2 ≤ (abs z * abs w) ^ 2 := by
        rw [mul_pow, abs_sq, abs_sq]
        unfold normSq
        nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
      exact le_of_sq_le_sq hsq (mul_nonneg (abs_nonneg z) (abs_nonneg w))
    rw [add_sq, abs_sq, abs_sq]
    simp only [normSq, add_re, add_im]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg z) (abs_nonneg w), h1⟩

lemma abs_sub_le (z w u : Cx) : abs (z - u) ≤ abs (z - w) + abs (w - u) := by
  have h : z - u = (z - w) + (w - u) := by ext <;> simp
  rw [h]; exact abs_add_le _ _

lemma abs_sub_rev (z w : Cx) : abs (z - w) = abs (w - z) := by
  have h : z - w = -(w - z) := by ext <;> simp
  rw [h, abs_neg]

noncomputable instance : CommRing Cx where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

noncomputable instance : Field Cx where
  exists_pair_ne := ⟨0, 1, fun h => by have := congrArg Cx.re h; norm_num at this⟩
  inv := Inv.inv
  div := Div.div
  div_eq_mul_inv _ _ := rfl
  mul_inv_cancel a ha := by
    have hpos : normSq a ≠ 0 := (normSq_pos ha).ne'
    ext
    · simp only [mul_re, inv_re, inv_im, one_re]
      have : a.re * (a.re / normSq a) - a.im * (-a.im / normSq a) = (a.re ^ 2 + a.im ^ 2) / normSq a := by ring
      rw [this]; unfold normSq; exact div_self hpos
    · simp only [mul_im, inv_re, inv_im, one_im]; ring
  inv_zero := by ext <;> simp [normSq]
  nnqsmul := _
  qsmul := _

@[simp] lemma ofReal_zero : ofReal 0 = 0 := rfl
@[simp] lemma ofReal_one : ofReal 1 = 1 := rfl
@[simp] lemma ofReal_add (a b : ℝ) : ofReal (a + b) = ofReal a + ofReal b := by ext <;> simp
@[simp] lemma ofReal_sub (a b : ℝ) : ofReal (a - b) = ofReal a - ofReal b := by ext <;> simp
@[simp] lemma ofReal_mul (a b : ℝ) : ofReal (a * b) = ofReal a * ofReal b := by ext <;> simp
@[simp] lemma ofReal_neg (a : ℝ) : ofReal (-a) = -ofReal a := by ext <;> simp
@[simp] lemma ofReal_div (a b : ℝ) : ofReal (a / b) = ofReal a / ofReal b := by
  by_cases hb : b = 0
  · subst hb; simp [div_eq_mul_inv]
  · rw [eq_div_iff (show ofReal b ≠ 0 by intro h; exact hb (congrArg Cx.re h))]
    rw [← ofReal_mul, div_mul_cancel₀ _ hb]

lemma abs_inv (z : Cx) : abs (z⁻¹) = (abs z)⁻¹ := by
  by_cases hz : z = 0
  · subst hz; simp [abs, normSq]
  · have h1 : abs z * abs z⁻¹ = 1 := by
      rw [← abs_mul, mul_inv_cancel₀ hz]; simp [abs, normSq]
    have hpos : abs z ≠ 0 := (abs_pos hz).ne'
    exact eq_inv_of_mul_eq_one_right h1

lemma abs_div (z w : Cx) : abs (z / w) = abs z / abs w := by
  rw [div_eq_mul_inv, abs_mul, abs_inv, div_eq_mul_inv]

lemma normSq_inv (z : Cx) : normSq (z⁻¹) = (normSq z)⁻¹ := by
  rw [← abs_sq, abs_inv, inv_pow, abs_sq]

lemma div_re (z w : Cx) : (z / w).re = (z.re * w.re + z.im * w.im) / normSq w := by
  change (z * w⁻¹).re = _
  simp only [mul_re, inv_re, inv_im]; ring

lemma div_im (z w : Cx) : (z / w).im = (z.im * w.re - z.re * w.im) / normSq w := by
  change (z * w⁻¹).im = _
  simp only [mul_im, inv_re, inv_im]; ring

lemma abs_sub_abs_le (z w : Cx) : abs z - abs w ≤ abs (z - w) := by
  have h := abs_add_le (z - w) w
  have : (z - w) + w = z := sub_add_cancel z w
  rw [this] at h; linarith

lemma ofReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ofReal (∑ i ∈ s, f i) = ∑ i ∈ s, ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma sum_re {ι : Type*} (s : Finset ι) (f : ι → Cx) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma sum_im {ι : Type*} (s : Finset ι) (f : ι → Cx) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma abs_sum_le {ι : Type*} (s : Finset ι) (f : ι → Cx) :
    abs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, abs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [abs, normSq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (by linarith)

end Cx

end ComplexNumbers

/-! ## Section 2: Self-Contained Exponential Function `rexp` -/

section Exponential

/-- Exponential series `rexp x = ∑' n, x^n / n!`. -/
noncomputable def rexp (x : ℝ) : ℝ := ∑' n : ℕ, x ^ n / (n.factorial : ℝ)

lemma summable_exp_term_norm (x : ℝ) : Summable fun n : ℕ => ‖x ^ n / (n.factorial : ℝ)‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |x|)
  have hN_ge : ∀ n ≥ N, |x| / ((n : ℝ) + 1) ≤ (1 / 2 : ℝ) := by
    intro n hn
    rw [div_le_iff₀ (by positivity)]
    have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have htail : ∀ k : ℕ, ‖x ^ (k + N) / ((k + N).factorial : ℝ)‖ ≤
      (‖x ^ N / (N.factorial : ℝ)‖) * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + N = (k + N) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hfac_pos : (0 : ℝ) < ((k + N).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hkn_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) + 1 := by positivity
      have hstep : ‖x ^ (k + N) * x / ((((k + N : ℕ) : ℝ) + 1) * ((k + N).factorial : ℝ))‖ =
          ‖x ^ (k + N) / ((k + N).factorial : ℝ)‖ * (|x| / (((k + N : ℕ) : ℝ) + 1)) := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_div,
          abs_of_pos hkn_pos, abs_of_pos hfac_pos]
        field_simp [hkn_pos.ne', hfac_pos.ne']
      rw [hstep, pow_succ]
      have h1 := hN_ge (k + N) (by omega)
      calc ‖x ^ (k + N) / ((k + N).factorial : ℝ)‖ * (|x| / (((k + N : ℕ) : ℝ) + 1))
          ≤ (‖x ^ N / (N.factorial : ℝ)‖ * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) := by gcongr
        _ = ‖x ^ N / (N.factorial : ℝ)‖ * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) := by ring
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) htail ?_
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma summable_exp_term (x : ℝ) : Summable fun n : ℕ => x ^ n / (n.factorial : ℝ) :=
  Summable.of_norm (summable_exp_term_norm x)

lemma rexp_zero : rexp 0 = 1 := by
  unfold rexp
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

lemma rexp_add (x y : ℝ) : rexp (x + y) = rexp x * rexp y := by
  unfold rexp
  have hx := summable_exp_term_norm x
  have hy := summable_exp_term_norm y
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx hy]
  congr 1; ext n
  rw [add_pow, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (x ^ i / i.factorial) * (y ^ j / j.factorial)) n]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch := Nat.choose_mul_factorial_mul_factorial hkn
  have hch' : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hch
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfnk : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcn : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  rw [← hch', ← div_eq_mul_inv]
  field_simp [hfk, hfnk, hcn]

lemma rexp_ge_one_add_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ rexp x := by
  unfold rexp
  have hsum : (∑ n ∈ Finset.range 2, x ^ n / (n.factorial : ℝ)) ≤ ∑' n, x ^ n / (n.factorial : ℝ) :=
    (summable_exp_term x).sum_le_tsum (Finset.range 2) (fun n _ => by positivity)
  simpa [Finset.sum_range_succ] using hsum

lemma rexp_pos (x : ℝ) : 0 < rexp x := by
  by_cases hx : 0 ≤ x
  · linarith [rexp_ge_one_add_of_nonneg hx]
  · push_neg at hx
    have hpos : 0 < rexp (-x) := by linarith [rexp_ge_one_add_of_nonneg (show 0 ≤ -x by linarith)]
    have hmul : rexp x * rexp (-x) = 1 := by rw [← rexp_add, add_neg_cancel, rexp_zero]
    nlinarith

lemma rexp_neg (x : ℝ) : rexp (-x) = (rexp x)⁻¹ := by
  have hmul : rexp x * rexp (-x) = 1 := by rw [← rexp_add, add_neg_cancel, rexp_zero]
  exact eq_inv_of_mul_eq_one_right hmul

lemma rexp_sub (x y : ℝ) : rexp (x - y) = rexp x / rexp y := by
  rw [sub_eq_add_neg, rexp_add, rexp_neg, div_eq_mul_inv]

lemma rexp_strictMono : StrictMono rexp := by
  intro a b hab
  have h1 : 1 < rexp (b - a) := by
    have := rexp_ge_one_add_of_nonneg (show 0 ≤ b - a by linarith)
    linarith
  have h2 : rexp b = rexp a * rexp (b - a) := by rw [← rexp_add]; congr 1; ring
  nlinarith [rexp_pos a]

lemma rexp_mono : Monotone rexp := rexp_strictMono.monotone

lemma rexp_ge_pow_div_fact {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ rexp x := by
  unfold rexp
  have h := (summable_exp_term x).sum_le_tsum {k} (fun n _ => by positivity)
  simpa using h

lemma rexp_tail_bound {h : ℝ} (hh : |h| ≤ 1) : |rexp h - 1 - h| ≤ h ^ 2 := by
  have hsum := summable_exp_term h
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have h01 : ∑ i ∈ Finset.range 2, h ^ i / (i.factorial : ℝ) = 1 + h := by
    simp [Finset.sum_range_succ]
  have heq : rexp h - 1 - h = ∑' k : ℕ, h ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    unfold rexp; linarith
  rw [heq]
  have hsumm_tail_norm : Summable fun k : ℕ => ‖h ^ (k + 2) / ((k + 2).factorial : ℝ)‖ :=
    (summable_nat_add_iff 2).mpr (summable_exp_term_norm h)
  have hbound : ∀ k : ℕ, ‖h ^ (k + 2) / ((k + 2).factorial : ℝ)‖ ≤ h ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hpow_le : |h| ^ (k + 2) ≤ h ^ 2 := by
      rw [pow_add, sq_abs]
      have hk : |h| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg h) hh
      nlinarith [sq_nonneg h]
    have hfac_ge_nat : ∀ j : ℕ, 2 ^ (j + 1) ≤ (j + 2).factorial := by
      intro j
      induction j with
      | zero => norm_num
      | succ m ihm =>
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, Nat.factorial_succ, pow_succ]
        have : 2 ≤ m + 3 := by omega
        nlinarith
    have hfac_ge : (2 : ℝ) ^ (k + 1) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast hfac_ge_nat k
    calc |h| ^ (k + 2) / ((k + 2).factorial : ℝ)
        ≤ h ^ 2 / (2 : ℝ) ^ (k + 1) := by
          exact div_le_div₀ (sq_nonneg h) hpow_le (by positivity) hfac_ge
      _ = h ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [one_div, inv_pow, div_eq_mul_inv]
  have hgeom : Summable fun k : ℕ => h ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    have : (fun k : ℕ => h ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) =
        fun k : ℕ => (h ^ 2 / 2) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ]; ring
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm_le : |∑' k : ℕ, h ^ (k + 2) / ((k + 2).factorial : ℝ)| ≤
      ∑' k : ℕ, h ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsumm_tail_norm).trans
      (Summable.tsum_le_tsum hbound hsumm_tail_norm hgeom)
  have hgeom_val : ∑' k : ℕ, h ^ 2 * (1 / 2 : ℝ) ^ (k + 1) = h ^ 2 := by
    have : (fun k : ℕ => h ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) =
        fun k : ℕ => (h ^ 2 / 2) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ]; ring
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  linarith

lemma hasDerivAt_rexp (x : ℝ) : HasDerivAt rexp (rexp x) x := by
  rw [hasDerivAt_iff_tendsto]
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min 1 (ε / (rexp x + 1)), lt_min zero_lt_one (by positivity [rexp_pos x]), fun y hlt => ?_⟩
  rw [Real.dist_eq] at hlt ⊢
  rw [sub_zero]
  by_cases hy : y = x
  · subst hy; simpa using hε
  set h := y - x
  have hne : h ≠ 0 := sub_ne_zero.mpr hy
  have hh1 : |h| ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
  have hhe : |h| < ε / (rexp x + 1) := hlt.trans_le (min_le_right _ _)
  have hdiff : rexp y - rexp x - h * rexp x = rexp x * (rexp h - 1 - h) := by
    have : y = x + h := by dsimp only [h]; ring
    rw [this, rexp_add]; ring
  rw [abs_of_nonneg (by positivity)]
  have hrew : ‖y - x‖⁻¹ * ‖rexp y - rexp x - (y - x) • rexp x‖ =
      |h|⁻¹ * (rexp x * |rexp h - 1 - h|) := by
    simp only [smul_eq_mul, Real.norm_eq_abs]
    change |h|⁻¹ * |rexp y - rexp x - h * rexp x| = |h|⁻¹ * (rexp x * |rexp h - 1 - h|)
    rw [hdiff, abs_mul, abs_of_pos (rexp_pos x)]
  rw [hrew]
  have h1 : |h|⁻¹ * |rexp h - 1 - h| ≤ |h| := by
    rw [← div_eq_inv_mul, div_le_iff₀ (abs_pos.mpr hne)]
    calc |rexp h - 1 - h| ≤ h ^ 2 := rexp_tail_bound hh1
      _ = |h| * |h| := by rw [← sq, sq_abs]
  calc |h|⁻¹ * (rexp x * |rexp h - 1 - h|) = rexp x * (|h|⁻¹ * |rexp h - 1 - h|) := by ring
    _ ≤ rexp x * |h| := mul_le_mul_of_nonneg_left h1 (rexp_pos x).le
    _ < rexp x * (ε / (rexp x + 1)) := mul_lt_mul_of_pos_left hhe (rexp_pos x)
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith [rexp_pos x])]
        nlinarith [rexp_pos x]

lemma continuous_rexp : Continuous rexp :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_rexp x).continuousAt

lemma tendsto_rexp_atTop : Tendsto rexp atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨max 0 M, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := (le_max_left 0 M).trans hx
  linarith [rexp_ge_one_add_of_nonneg hx0, le_max_right 0 M]

lemma tendsto_rexp_atBot : Tendsto rexp atBot (𝓝 0) := by
  have h : rexp = fun x => (rexp (-x))⁻¹ := by ext x; rw [rexp_neg, inv_inv]
  rw [h]
  exact tendsto_inv_atTop_zero.comp (tendsto_rexp_atTop.comp tendsto_neg_atBot_atTop)

/-- Alternating-series upper bound `rexp (-u) ≤ 1 - u + u^2 / 2` for `0 ≤ u ≤ 1`. -/
lemma rexp_neg_le_quad {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    rexp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hsum := summable_exp_term (-u)
  have hsplit := hsum.sum_add_tsum_nat_add 3
  have h012 : ∑ i ∈ Finset.range 3, (-u) ^ i / (i.factorial : ℝ) = 1 - u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ]; ring
  have htail_nonpos : ∑' k : ℕ, (-u) ^ (k + 3) / ((k + 3).factorial : ℝ) ≤ 0 := by
    -- Pair terms (2m + 3) and (2m + 4): each pair is ≤ 0 since u ≤ 1 ≤ 2m + 4
    have hsumm : Summable fun k : ℕ => (-u) ^ (k + 3) / ((k + 3).factorial : ℝ) :=
      (summable_nat_add_iff 3).mpr hsum
    have hpair : ∀ m : ℕ,
        (-u) ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) +
          (-u) ^ (2 * m + 4) / ((2 * m + 4).factorial : ℝ) ≤ 0 := by
      intro m
      set r := 2 * m + 3
      have heven : (-u) ^ (r + 1) = u ^ (r + 1) := by
        rw [show r + 1 = 2 * (m + 2) by omega, neg_pow, Even.neg_one_pow (even_two_mul _), one_mul]
      have hodd : (-u) ^ r = -(u ^ r) := by
        rw [show r = 2 * (m + 1) + 1 by omega, pow_succ, neg_pow,
          Even.neg_one_pow (even_two_mul _), one_mul]; ring
      have hstep : u ^ (r + 1) / ((r + 1).factorial : ℝ) =
          u ^ r * u / (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) := by
        rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      rw [show 2 * m + 4 = r + 1 by omega, hodd, heven, hstep]
      have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      have h1 : u ≤ ((r + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + 1)
        linarith
      have hdiv_le : u ^ r * u / (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) ≤
          u ^ r / (r.factorial : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hfac_pos]
        have hpow : 0 ≤ u ^ r := pow_nonneg hu0 r
        have hmul : u ^ r * u ≤ u ^ r * ((r + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 hpow
        nlinarith
      rw [neg_div]; linarith
    have hlim : Tendsto (fun N => ∑ k ∈ Finset.range (2 * N), (-u) ^ (k + 3) / ((k + 3).factorial : ℝ))
        atTop (𝓝 (∑' k : ℕ, (-u) ^ (k + 3) / ((k + 3).factorial : ℝ))) :=
      hsumm.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
    refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have hp := hpair N
      have h2 : 2 * N + 1 + 3 = 2 * N + 4 := by omega
      rw [h2]
      linarith
  unfold rexp; linarith

end Exponential

/-! ## Section 3: Real Symmetric Spectral Theorem and Unique PSD Matrix Square Root -/

section PsdSqrt

/-- A real square matrix `A` is positive semidefinite iff it is symmetric and `vᵀ A v ≥ 0`. -/
def IsPsd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v)

/-- A real square matrix `A` is strictly positive definite iff it is symmetric and `vᵀ A v > 0` for `v ≠ 0`. -/
def IsPosDefMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.IsSymm ∧ ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)

lemma isPsd_transpose_mul_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsPsd (Mᵀ * M) := by
  refine ⟨?_, fun v => ?_⟩
  · simp [Matrix.IsSymm, Matrix.transpose_mul]
  · calc 0 ≤ (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      _ = ((M *ᵥ v) ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec (M *ᵥ v) M v
      _ = (Mᵀ *ᵥ (M *ᵥ v)) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]

lemma isPsd_submatrix {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPsd A) (e : Fin m → Fin n) :
    IsPsd (A.submatrix e e) := by
  refine ⟨?_, fun v => ?_⟩
  · ext i j; exact congrFun (congrFun hA.1.eq (e i)) (e j)
  · classical
    let w : Fin n → ℝ := fun k => ∑ i : Fin m, if e i = k then v i else 0
    have hw : w ⬝ᵥ (A *ᵥ w) = v ⬝ᵥ ((A.submatrix e e) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, w]
      calc ∑ k : Fin n, (∑ i : Fin m, if e i = k then v i else 0) *
              ∑ l : Fin n, A k l * (∑ j : Fin m, if e j = l then v j else 0)
          = ∑ k : Fin n, ∑ i : Fin m, (if e i = k then v i else 0) *
              ∑ l : Fin n, ∑ j : Fin m, A k l * (if e j = l then v j else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; refine Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
        _ = ∑ i : Fin m, ∑ k : Fin n, (if e i = k then v i else 0) *
              ∑ j : Fin m, ∑ l : Fin n, A k l * (if e j = l then v j else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
            congr 1; rw [Finset.sum_comm]
        _ = ∑ i : Fin m, v i * ∑ j : Fin m, A (e i) (e j) * v j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single (e i)]
            · simp only [↓reduceIte]; congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single (e j)]
              · simp
              · intro l _ hl; simp [Ne.symm hl]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k _ hk; simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hw]; exact hA.2 w

private lemma dotProduct_self_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    ext i
    have hsum : ∑ j : Fin n, v j * v j = 0 := h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).mp hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp

private lemma exists_unit_eigenvector_of_isSymm {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) :
    ∃ (u : Fin (n + 1) → ℝ) (lam : ℝ), u ⬝ᵥ u = 1 ∧ A *ᵥ u = lam • u := by
  let S : Set (Fin (n + 1) → ℝ) := {v | v ⬝ᵥ v = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq (by unfold dotProduct; fun_prop) continuous_const
  have hS_sub : S ⊆ Metric.closedBall (0 : Fin (n + 1) → ℝ) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : v i ^ 2 ≤ 1 := by
      have h1 : v i * v i ≤ ∑ j : Fin (n + 1), v j * v j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      have hv' : ∑ j : Fin (n + 1), v j * v j = 1 := hv
      nlinarith
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact hle
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : Fin (n + 1) → ℝ) 1).of_isClosed_subset hS_closed hS_sub
  have hS_nonempty : S.Nonempty := ⟨Pi.single 0 1, by simp [S, dotProduct, Pi.single_apply]⟩
  have hcont : Continuous fun v : Fin (n + 1) → ℝ => v ⬝ᵥ (A *ᵥ v) := by
    change Continuous fun v : Fin (n + 1) → ℝ => ∑ i, v i * ∑ j, A i j * v j
    fun_prop
  obtain ⟨u, huS, huMax⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont.continuousOn
  have hu_dot : u ⬝ᵥ u = 1 := huS
  set lam : ℝ := u ⬝ᵥ (A *ᵥ u)
  refine ⟨u, lam, hu_dot, ?_⟩
  have hsymm_dot : ∀ v w : Fin (n + 1) → ℝ, v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
    intro v w
    calc v ⬝ᵥ (A *ᵥ w) = (v ᵥ* A) ⬝ᵥ w := Matrix.dotProduct_mulVec v A w
      _ = (Aᵀ *ᵥ v) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
      _ = (A *ᵥ v) ⬝ᵥ w := by rw [hA.eq]
      _ = w ⬝ᵥ (A *ᵥ v) := dotProduct_comm _ _
  have horth : ∀ w : Fin (n + 1) → ℝ, u ⬝ᵥ w = 0 → w ⬝ᵥ (A *ᵥ u - lam • u) = 0 := by
    intro w hwu
    have hquad : ∀ t : ℝ, 2 * t * (w ⬝ᵥ (A *ᵥ u)) + t ^ 2 * (w ⬝ᵥ (A *ᵥ w) - lam * (w ⬝ᵥ w)) ≤ 0 := by
      intro t
      set v := u + t • w
      have hvv : v ⬝ᵥ v = 1 + t ^ 2 * (w ⬝ᵥ w) := by
        simp only [v, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hu_dot, hwu, dotProduct_comm w u]
        ring
      have hvv_pos : 0 < v ⬝ᵥ v := by
        rw [hvv]
        have : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
        positivity
      set r := Real.sqrt (v ⬝ᵥ v)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hvv_pos
      have hr2 : r ^ 2 = v ⬝ᵥ v := Real.sq_sqrt hvv_pos.le
      have hnormS : (r⁻¹ • v) ∈ S := by
        simp only [S, Set.mem_setOf_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have : r⁻¹ * (r⁻¹ * (v ⬝ᵥ v)) = (v ⬝ᵥ v) / r ^ 2 := by ring
        rw [this, hr2, div_self hvv_pos.ne']
      have hle : (r⁻¹ • v) ⬝ᵥ (A *ᵥ (r⁻¹ • v)) ≤ lam := huMax hnormS
      have hscale : (r⁻¹ • v) ⬝ᵥ (A *ᵥ (r⁻¹ • v)) = (v ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ v) := by
        simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← hr2]; ring
      rw [hscale, div_le_iff₀ hvv_pos] at hle
      have hexp : v ⬝ᵥ (A *ᵥ v) = lam + 2 * t * (w ⬝ᵥ (A *ᵥ u)) + t ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
        simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm_dot u w]
        dsimp only [lam]; ring
      rw [hexp, hvv] at hle
      linarith
    set b := w ⬝ᵥ (A *ᵥ u)
    set c := w ⬝ᵥ (A *ᵥ w) - lam * (w ⬝ᵥ w)
    have hb0 : b = 0 := by
      by_contra hne
      set t₀ := b / (|c| + 1)
      have hpos : 0 < |c| + 1 := by positivity
      have h1 := hquad t₀
      have h2 : 2 * t₀ * b + t₀ ^ 2 * c = b ^ 2 * (2 * (|c| + 1) + c) / (|c| + 1) ^ 2 := by
        dsimp only [t₀]; field_simp [hpos.ne']
      have hnum : 0 < 2 * (|c| + 1) + c := by linarith [neg_abs_le c]
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hne
      have hpos_all : 0 < b ^ 2 * (2 * (|c| + 1) + c) / (|c| + 1) ^ 2 := by positivity
      linarith
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm w u, hwu, mul_zero, sub_zero]
    exact hb0
  set r := A *ᵥ u - lam • u
  have hru : u ⬝ᵥ r = 0 := by
    simp only [r, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_dot, mul_one, lam, sub_self]
  have hrr : r ⬝ᵥ r = 0 := horth r hru
  exact sub_eq_zero.mp ((dotProduct_self_eq_zero_iff r).mp hrr)

private lemma exists_orth_mulVec_e0 {n : ℕ} (u : Fin (n + 1) → ℝ) (hu : u ⬝ᵥ u = 1) :
    ∃ H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Hᵀ * H = 1 ∧ H * Hᵀ = 1 ∧ H *ᵥ Pi.single 0 1 = u := by
  let e0 : Fin (n + 1) → ℝ := Pi.single 0 1
  have he0 : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
  by_cases h : u = e0
  · refine ⟨1, by simp, by simp, ?_⟩
    rw [Matrix.one_mulVec]; exact h.symm
  · set v := u - e0
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr h
    have hvv_pos : 0 < v ⬝ᵥ v := by
      have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      exact lt_of_le_of_ne hnn (Ne.symm fun h0 => hv_ne ((dotProduct_self_eq_zero_iff v).mp h0))
    set c : ℝ := 2 / (v ⬝ᵥ v)
    let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := 1 - c • Matrix.vecMulVec v v
    have hH_symm : Hᵀ = H := by
      ext i j
      simp only [H, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, eq_comm (a := j) (b := i)]
      ring
    have hH_mul : H * H = 1 := by
      ext i j
      have hvv_mul : (Matrix.vecMulVec v v * Matrix.vecMulVec v v) i j =
          (v ⬝ᵥ v) * Matrix.vecMulVec v v i j := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct]
        calc ∑ k, (v i * v k) * (v k * v j) = (∑ k, v k * v k) * (v i * v j) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = (∑ k, v k * v k) * (v i * v j) := rfl
      have h1 : (H * H) i j =
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j -
            2 * c * Matrix.vecMulVec v v i j + c ^ 2 * (v ⬝ᵥ v) * Matrix.vecMulVec v v i j := by
        simp only [H, sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hvv_mul]
        ring
      rw [h1]
      have hc : c ^ 2 * (v ⬝ᵥ v) = 2 * c := by
        dsimp only [c]; field_simp [hvv_pos.ne']
      rw [hc]; ring
    have hHe0 : H *ᵥ e0 = u := by
      have hve0 : 2 * (v ⬝ᵥ e0) = -(v ⬝ᵥ v) := by
        have hv1 : v ⬝ᵥ v = 2 - 2 * (u ⬝ᵥ e0) := by
          simp only [v, sub_dotProduct, dotProduct_sub, hu, he0, dotProduct_comm e0 u]; ring
        have hv2 : v ⬝ᵥ e0 = u ⬝ᵥ e0 - 1 := by
          simp only [v, sub_dotProduct, he0]
        linarith
      ext i
      have hvm : (Matrix.vecMulVec v v *ᵥ e0) i = (v ⬝ᵥ e0) * v i := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        calc ∑ j, (v i * v j) * e0 j = (∑ j, v j * e0 j) * v i := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = (∑ j, v j * e0 j) * v i := rfl
      simp only [H, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hvm]
      have hcv : c * (v ⬝ᵥ e0) = -1 := by
        dsimp only [c]; field_simp [hvv_pos.ne']; linarith
      rw [← mul_assoc, hcv]
      simp only [v, Pi.sub_apply]
      ring
    exact ⟨H, by rw [hH_symm, hH_mul], by rw [hH_symm, hH_mul], hHe0⟩

lemma real_spectral_theorem : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), A.IsSymm →
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * Matrix.diagonal d * Qᵀ := by
  intro n
  induction n with
  | zero =>
    intro A _
    refine ⟨1, fun i => i.elim0, by simp, by simp, ?_⟩
    ext i; exact i.elim0
  | succ m ih =>
    intro A hA
    obtain ⟨u, lam, hu, hAu⟩ := exists_unit_eigenvector_of_isSymm hA
    obtain ⟨H, hHtH, hHHt, hHe0⟩ := exists_orth_mulVec_e0 u hu
    let M := Hᵀ * A * H
    have hM_symm : M.IsSymm := by
      simp only [Matrix.IsSymm, M, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
        Matrix.mul_assoc]
    let e0 : Fin (m + 1) → ℝ := Pi.single 0 1
    have hMe0 : M *ᵥ e0 = lam • e0 := by
      calc M *ᵥ e0 = Hᵀ *ᵥ (A *ᵥ (H *ᵥ e0)) := by
            simp only [M, ← Matrix.mulVec_mulVec]
        _ = Hᵀ *ᵥ (lam • u) := by rw [hHe0, hAu]
        _ = lam • (Hᵀ *ᵥ (H *ᵥ e0)) := by rw [Matrix.mulVec_smul, hHe0]
        _ = lam • e0 := by rw [Matrix.mulVec_mulVec, hHtH, Matrix.one_mulVec]
    have hMcol0 : ∀ i : Fin (m + 1), M i 0 = if i = 0 then lam else 0 := by
      intro i
      have h1 := congrFun hMe0 i
      have h2 : (M *ᵥ e0) i = M i 0 := by
        simp [e0, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h2] at h1
      simpa [e0, Pi.smul_apply, Pi.single_apply] using h1
    have hMrow0 : ∀ j : Fin (m + 1), M 0 j = if j = 0 then lam else 0 := by
      intro j
      have h1 : Mᵀ j 0 = M j 0 := congrFun (congrFun hM_symm.eq j) 0
      simpa [Matrix.transpose_apply] using h1.trans (hMcol0 j)
    let B : Matrix (Fin m) (Fin m) ℝ := M.submatrix Fin.succ Fin.succ
    have hB_symm : B.IsSymm := by
      ext i j; exact congrFun (congrFun hM_symm.eq i.succ) j.succ
    obtain ⟨Q₀, d₀, hQ₀t, hQ₀, hB_eq⟩ := ih B hB_symm
    let P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => Q₀ i' j') j) i
    have hPtP : Pᵀ * P = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [P, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero j')]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_succ]
      · have h := congrFun (congrFun hQ₀t i') j'
        simpa [P, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h
    have hPPt : P * Pᵀ = 1 := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [P, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero j')]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_succ]
      · have h := congrFun (congrFun hQ₀ i') j'
        simpa [P, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h
    let d : Fin (m + 1) → ℝ := Fin.cons lam d₀
    have hM_diag : M = P * Matrix.diagonal d * Pᵀ := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [hMcol0 0, P, d, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
      · simp [hMrow0 j'.succ, P, d, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
      · simp [hMcol0 i'.succ, P, d, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ]
      · have h := congrFun (congrFun hB_eq i') j'
        simpa [B, P, d, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ] using h
    let Q := H * P
    refine ⟨Q, d, ?_, ?_, ?_⟩
    · calc Qᵀ * Q = Pᵀ * (Hᵀ * H) * P := by simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hHtH, Matrix.mul_one, hPtP]
    · calc Q * Qᵀ = H * (P * Pᵀ) * Hᵀ := by simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hPPt, Matrix.mul_one, hHHt]
    · calc A = H * (Hᵀ * A * H) * Hᵀ := by
            simp only [Matrix.mul_assoc, hHHt, Matrix.mul_one]
            rw [← Matrix.mul_assoc H Hᵀ, hHHt, Matrix.one_mul]
        _ = H * (P * Matrix.diagonal d * Pᵀ) * Hᵀ := by rw [← hM_diag]
        _ = Q * Matrix.diagonal d * Qᵀ := by simp only [Q, Matrix.transpose_mul, Matrix.mul_assoc]

theorem existsUnique_psdSqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPsd A) :
    ∃! R : Matrix (Fin n) (Fin n) ℝ, IsPsd R ∧ R * R = A := by
  obtain ⟨Q, d, hQtQ, hQQt, hA_eq⟩ := real_spectral_theorem n A hA.1
  have hd_nn : ∀ i, 0 ≤ d i := by
    intro i
    have hpos := hA.2 (Q *ᵥ Pi.single i 1)
    have hval : (Q *ᵥ Pi.single i 1) ⬝ᵥ (A *ᵥ (Q *ᵥ Pi.single i 1)) = d i := by
      have h1 : A *ᵥ (Q *ᵥ Pi.single i 1) = Q *ᵥ (Matrix.diagonal d *ᵥ Pi.single i 1) := by
        rw [hA_eq]
        calc (Q * Matrix.diagonal d * Qᵀ) *ᵥ (Q *ᵥ Pi.single i 1)
            = (Q * Matrix.diagonal d * (Qᵀ * Q)) *ᵥ Pi.single i 1 := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = Q *ᵥ (Matrix.diagonal d *ᵥ Pi.single i 1) := by
              rw [hQtQ, Matrix.mul_one, Matrix.mulVec_mulVec]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
      simp [Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]
    linarith
  let R := Q * Matrix.diagonal (fun i => Real.sqrt (d i)) * Qᵀ
  have hR_psd : IsPsd R := by
    refine ⟨?_, fun v => ?_⟩
    · simp only [Matrix.IsSymm, R, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
    · set w := Qᵀ *ᵥ v
      have hval : v ⬝ᵥ (R *ᵥ v) = ∑ i, Real.sqrt (d i) * (w i) ^ 2 := by
        have h1 : R *ᵥ v = Q *ᵥ (Matrix.diagonal (fun i => Real.sqrt (d i)) *ᵥ w) := by
          simp only [R, w, ← Matrix.mulVec_mulVec]
        rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        change w ⬝ᵥ (Matrix.diagonal (fun i => Real.sqrt (d i)) *ᵥ w) = _
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hval]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hR_sq : R * R = A := by
    have hdiag_sq : Matrix.diagonal (fun i => Real.sqrt (d i)) *
        Matrix.diagonal (fun i => Real.sqrt (d i)) = Matrix.diagonal d := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact Real.mul_self_sqrt (hd_nn i)
    calc R * R = Q * Matrix.diagonal (fun i => Real.sqrt (d i)) * (Qᵀ * Q) *
          Matrix.diagonal (fun i => Real.sqrt (d i)) * Qᵀ := by simp only [R, Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i => Real.sqrt (d i)) *
          Matrix.diagonal (fun i => Real.sqrt (d i))) * Qᵀ := by
          rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal d * Qᵀ := by rw [hdiag_sq]
      _ = A := hA_eq.symm
  refine ⟨R, ⟨hR_psd, hR_sq⟩, ?_⟩
  intro R' ⟨hR'_psd, hR'_sq⟩
  obtain ⟨P, s, hPtP, hPPt, hR'_eq⟩ := real_spectral_theorem n R' hR'_psd.1
  have hs_nn : ∀ j, 0 ≤ s j := by
    intro j
    have hpos := hR'_psd.2 (P *ᵥ Pi.single j 1)
    have hval : (P *ᵥ Pi.single j 1) ⬝ᵥ (R' *ᵥ (P *ᵥ Pi.single j 1)) = s j := by
      have h1 : R' *ᵥ (P *ᵥ Pi.single j 1) = P *ᵥ (Matrix.diagonal s *ᵥ Pi.single j 1) := by
        rw [hR'_eq]
        calc (P * Matrix.diagonal s * Pᵀ) *ᵥ (P *ᵥ Pi.single j 1)
            = (P * Matrix.diagonal s * (Pᵀ * P)) *ᵥ Pi.single j 1 := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = P *ᵥ (Matrix.diagonal s *ᵥ Pi.single j 1) := by
              rw [hPtP, Matrix.mul_one, Matrix.mulVec_mulVec]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
      simp [Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]
    linarith
  have hR'_sq_diag : R' * R' = P * Matrix.diagonal (fun j => s j ^ 2) * Pᵀ := by
    have hdiag_sq : Matrix.diagonal s * Matrix.diagonal s = Matrix.diagonal (fun j => s j ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j; ring
    calc R' * R' = P * Matrix.diagonal s * (Pᵀ * P) * Matrix.diagonal s * Pᵀ := by
          simp only [hR'_eq, Matrix.mul_assoc]
      _ = P * (Matrix.diagonal s * Matrix.diagonal s) * Pᵀ := by
          rw [hPtP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P * Matrix.diagonal (fun j => s j ^ 2) * Pᵀ := by rw [hdiag_sq]
  have hcomm_sq : Pᵀ * A * Q = Matrix.diagonal (fun j => s j ^ 2) * (Pᵀ * Q) ∧
      Pᵀ * A * Q = (Pᵀ * Q) * Matrix.diagonal d := by
    constructor
    · calc Pᵀ * A * Q = Pᵀ * (P * Matrix.diagonal (fun j => s j ^ 2) * Pᵀ) * Q := by
            rw [← hR'_sq, hR'_sq_diag]
        _ = (Pᵀ * P) * Matrix.diagonal (fun j => s j ^ 2) * (Pᵀ * Q) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => s j ^ 2) * (Pᵀ * Q) := by rw [hPtP, Matrix.one_mul]
    · calc Pᵀ * A * Q = Pᵀ * (Q * Matrix.diagonal d * Qᵀ) * Q := by rw [hA_eq]
        _ = (Pᵀ * Q) * Matrix.diagonal d * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
        _ = (Pᵀ * Q) * Matrix.diagonal d := by rw [hQtQ, Matrix.mul_one]
  have hcomm : Matrix.diagonal s * (Pᵀ * Q) = (Pᵀ * Q) * Matrix.diagonal (fun i => Real.sqrt (d i)) := by
    ext j i
    have hsq := congrFun (congrFun (hcomm_sq.1.symm.trans hcomm_sq.2) j) i
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hsq ⊢
    by_cases h0 : (Pᵀ * Q) j i = 0
    · simp [h0]
    · have hsq_eq : s j ^ 2 = (Real.sqrt (d i)) ^ 2 := by
        rw [Real.sq_sqrt (hd_nn i)]
        exact mul_right_cancel₀ h0 (by linarith)
      have heq : s j = Real.sqrt (d i) := by
        nlinarith [hs_nn j, Real.sqrt_nonneg (d i)]
      rw [heq]; ring
  calc R' = P * Matrix.diagonal s * Pᵀ := hR'_eq
    _ = P * (Matrix.diagonal s * (Pᵀ * Q)) * Qᵀ := by
        simp only [Matrix.mul_assoc, hQQt, Matrix.mul_one]
    _ = P * ((Pᵀ * Q) * Matrix.diagonal (fun i => Real.sqrt (d i))) * Qᵀ := by rw [hcomm]
    _ = (P * Pᵀ) * Q * Matrix.diagonal (fun i => Real.sqrt (d i)) * Qᵀ := by
        simp only [Matrix.mul_assoc]
    _ = R := by rw [hPPt, Matrix.one_mul]

noncomputable def psdSqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  open Classical in
  if h : IsPsd A then Classical.choose (existsUnique_psdSqrt h) else 0

lemma psdSqrt_isPsd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPsd A) :
    IsPsd (psdSqrt A) := by
  classical
  simp only [psdSqrt, dif_pos hA]
  exact (Classical.choose_spec (existsUnique_psdSqrt hA)).1.1

lemma psdSqrt_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsPsd A) :
    psdSqrt A * psdSqrt A = A := by
  classical
  simp only [psdSqrt, dif_pos hA]
  exact (Classical.choose_spec (existsUnique_psdSqrt hA)).1.2

lemma psdSqrt_eq_iff {n : ℕ} {A R : Matrix (Fin n) (Fin n) ℝ} (hA : IsPsd A) (hR : IsPsd R) :
    psdSqrt A = R ↔ R * R = A := by
  classical
  constructor
  · rintro rfl; exact psdSqrt_mul_self hA
  · intro hsq
    simp only [psdSqrt, dif_pos hA]
    exact ((Classical.choose_spec (existsUnique_psdSqrt hA)).2 R ⟨hR, hsq⟩).symm

end PsdSqrt

/-! ## Section 4: 1D Riemann Integration, FTC, 2D Fubini, Improper Integrals, and Cauchy Rectangle -/

section OneDimIntegration

/-- Uniform midpoint Riemann sum with `n + 1` subintervals on `[a, b]`. -/
noncomputable def riemannSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / ((n : ℝ) + 1)) *
    ∑ k : Fin (n + 1), f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1))

/-- Predicate `HasRInt f a b I`: uniform midpoint Riemann sums converge to `I`. -/
def HasRInt (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  Tendsto (riemannSum f a b) atTop (𝓝 I)

def RIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I : ℝ, HasRInt f a b I

noncomputable def rInt (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  open Classical in
  if h : RIntegrable f a b then Classical.choose h else 0

lemma hasRInt_unique {f : ℝ → ℝ} {a b I J : ℝ} (hI : HasRInt f a b I) (hJ : HasRInt f a b J) :
    I = J :=
  tendsto_nhds_unique hI hJ

lemma hasRInt_rInt {f : ℝ → ℝ} {a b : ℝ} (h : RIntegrable f a b) : HasRInt f a b (rInt a b f) := by
  classical
  simp only [rInt, dif_pos h]
  exact Classical.choose_spec h

lemma rInt_eq_of_hasRInt {f : ℝ → ℝ} {a b I : ℝ} (h : HasRInt f a b I) : rInt a b f = I :=
  hasRInt_unique (hasRInt_rInt ⟨I, h⟩) h

lemma riemannSum_self (f : ℝ → ℝ) (a : ℝ) (n : ℕ) : riemannSum f a a n = 0 := by
  simp [riemannSum]

lemma hasRInt_self (f : ℝ → ℝ) (a : ℝ) : HasRInt f a a 0 := by
  rw [HasRInt, show riemannSum f a a = fun _ => 0 from funext (riemannSum_self f a)]
  exact tendsto_const_nhds

lemma rInt_self (f : ℝ → ℝ) (a : ℝ) : rInt a a f = 0 :=
  rInt_eq_of_hasRInt (hasRInt_self f a)

lemma riemannSum_const (c a b : ℝ) (n : ℕ) : riemannSum (fun _ => c) a b n = c * (b - a) := by
  unfold riemannSum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

lemma hasRInt_const (c a b : ℝ) : HasRInt (fun _ => c) a b (c * (b - a)) := by
  rw [HasRInt, show riemannSum (fun _ => c) a b = fun _ => c * (b - a) from
    funext (riemannSum_const c a b)]
  exact tendsto_const_nhds

lemma hasRInt_add {f g : ℝ → ℝ} {a b I J : ℝ} (hf : HasRInt f a b I) (hg : HasRInt g a b J) :
    HasRInt (fun x => f x + g x) a b (I + J) := by
  have heq : riemannSum (fun x => f x + g x) a b = fun n => riemannSum f a b n + riemannSum g a b n := by
    ext n; unfold riemannSum; rw [Finset.sum_add_distrib, mul_add]
  rw [HasRInt, heq]
  exact hf.add hg

lemma hasRInt_sub {f g : ℝ → ℝ} {a b I J : ℝ} (hf : HasRInt f a b I) (hg : HasRInt g a b J) :
    HasRInt (fun x => f x - g x) a b (I - J) := by
  have heq : riemannSum (fun x => f x - g x) a b = fun n => riemannSum f a b n - riemannSum g a b n := by
    ext n; unfold riemannSum; rw [Finset.sum_sub_distrib, mul_sub]
  rw [HasRInt, heq]
  exact hf.sub hg

lemma hasRInt_const_mul {f : ℝ → ℝ} {a b I : ℝ} (c : ℝ) (hf : HasRInt f a b I) :
    HasRInt (fun x => c * f x) a b (c * I) := by
  have heq : riemannSum (fun x => c * f x) a b = fun n => c * riemannSum f a b n := by
    ext n; unfold riemannSum; rw [← Finset.mul_sum]; ring
  rw [HasRInt, heq]
  exact hf.const_mul c

lemma hasRInt_neg {f : ℝ → ℝ} {a b I : ℝ} (hf : HasRInt f a b I) :
    HasRInt (fun x => -f x) a b (-I) := by
  simpa using hasRInt_const_mul (-1) hf

lemma hasRInt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ} {I : ι → ℝ}
    (h : ∀ i ∈ s, HasRInt (f i) a b (I i)) :
    HasRInt (fun x => ∑ i ∈ s, f i x) a b (∑ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasRInt_const 0 a b
  | insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using hasRInt_add h1 h2

lemma midpoint_mem_Ioo {a b : ℝ} (hab : a < b) (n : ℕ) (k : Fin (n + 1)) :
    a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1) ∈ Set.Ioo a b := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk_lt : ((k : ℕ) : ℝ) + 1 / 2 < (n : ℝ) + 1 := by
    have hk' : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
    have : ((k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk'
    linarith
  have hk_pos : (0 : ℝ) < ((k : ℕ) : ℝ) + 1 / 2 := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  constructor
  · have : 0 < (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1) := by positivity
    linarith
  · have : (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1) < b - a := by
      rw [div_lt_iff₀ hn]; nlinarith
    linarith

lemma midpoint_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) (k : Fin (n + 1)) :
    a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1) ∈ Set.Icc a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · exact Set.Ioo_subset_Icc_self (midpoint_mem_Ioo hlt n k)

lemma hasRInt_congr {f g : ℝ → ℝ} {a b I : ℝ} (hab : a ≤ b)
    (hfg : ∀ x ∈ Set.Ioo a b, f x = g x) (hf : HasRInt f a b I) : HasRInt g a b I := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hI : I = 0 := hasRInt_unique hf (hasRInt_self f a)
    subst hI; exact hasRInt_self g a
  · have heq : riemannSum f a b = riemannSum g a b := by
      ext n; unfold riemannSum; congr 1
      exact Finset.sum_congr rfl fun k _ => hfg _ (midpoint_mem_Ioo hlt n k)
    rwa [HasRInt, ← heq]

lemma hasRInt_mono {f g : ℝ → ℝ} {a b I J : ℝ} (hab : a ≤ b)
    (hf : HasRInt f a b I) (hg : HasRInt g a b J)
    (hle : ∀ x ∈ Set.Icc a b, f x ≤ g x) : I ≤ J := by
  refine le_of_tendsto_of_tendsto hf hg (Eventually.of_forall fun n => ?_)
  unfold riemannSum
  refine mul_le_mul_of_nonneg_left ?_ (by positivity [sub_nonneg.mpr hab])
  exact Finset.sum_le_sum fun k _ => hle _ (midpoint_mem_Icc hab n k)

lemma abs_hasRInt_le_const {f : ℝ → ℝ} {a b I M : ℝ} (hab : a ≤ b)
    (hf : HasRInt f a b I) (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) : |I| ≤ M * (b - a) := by
  have h1 : ∀ n, |riemannSum f a b n| ≤ M * (b - a) := by
    intro n
    unfold riemannSum
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hab) hn.le)]
    calc (b - a) / ((n : ℝ) + 1) * |∑ k : Fin (n + 1), f _|
        ≤ (b - a) / ((n : ℝ) + 1) * ∑ k : Fin (n + 1), |f _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity [sub_nonneg.mpr hab])
      _ ≤ (b - a) / ((n : ℝ) + 1) * ∑ _k : Fin (n + 1), M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hM _ (midpoint_mem_Icc hab n k))
            (by positivity [sub_nonneg.mpr hab])
      _ = M * (b - a) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          field_simp [hn.ne']
  exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hf) (Eventually.of_forall h1)

lemma abs_hasRInt_le {f : ℝ → ℝ} {a b I J : ℝ} (hab : a ≤ b)
    (hf : HasRInt f a b I) (habs : HasRInt (fun x => |f x|) a b J) : |I| ≤ J := by
  have h1 : I ≤ J := hasRInt_mono hab hf habs fun x _ => le_abs_self (f x)
  have h2 : -I ≤ J := hasRInt_mono hab (hasRInt_neg hf) habs fun x _ => neg_le_abs (f x)
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma riemannSum_affine (f : ℝ → ℝ) (a b c d : ℝ) (hc : c ≠ 0) (n : ℕ) :
    riemannSum (fun x => f (c * x + d)) a b n = c⁻¹ * riemannSum f (c * a + d) (c * b + d) n := by
  unfold riemannSum
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hpt : ∀ k : Fin (n + 1),
      c * (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)) + d =
      (c * a + d) + (((k : ℕ) : ℝ) + 1 / 2) * ((c * b + d) - (c * a + d)) / ((n : ℝ) + 1) := by
    intro k; field_simp [hn]; ring
  simp_rw [hpt]
  rw [← mul_assoc]
  congr 1
  field_simp [hc, hn]; ring

lemma hasRInt_affine {f : ℝ → ℝ} {a b c d I : ℝ} (hc : c ≠ 0)
    (hf : HasRInt f (c * a + d) (c * b + d) I) :
    HasRInt (fun x => f (c * x + d)) a b (c⁻¹ * I) := by
  have heq : riemannSum (fun x => f (c * x + d)) a b =
      fun n => c⁻¹ * riemannSum f (c * a + d) (c * b + d) n := by
    ext n; exact riemannSum_affine f a b c d hc n
  rw [HasRInt, heq]
  exact hf.const_mul c⁻¹

lemma riemannSum_neg_arg (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    riemannSum (fun x => f (-x)) a b n = riemannSum f (-b) (-a) n := by
  unfold riemannSum
  rw [show -a - -b = b - a by ring]
  congr 1
  refine Finset.sum_equiv (Fin.revPerm) (by simp) fun k _ => ?_
  have hrev : ((Fin.revPerm k : ℕ) : ℝ) = (n : ℝ) - ((k : ℕ) : ℝ) := by
    have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
    have hval : (Fin.revPerm k : ℕ) = n - (k : ℕ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [hval, Nat.cast_sub hk]
  rw [hrev]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hn]; ring

lemma hasRInt_neg_arg {f : ℝ → ℝ} {a b I : ℝ} (hf : HasRInt f (-b) (-a) I) :
    HasRInt (fun x => f (-x)) a b I := by
  rwa [HasRInt, show riemannSum (fun x => f (-x)) a b = riemannSum f (-b) (-a) from
    funext (riemannSum_neg_arg f a b)]

/-- Subdividing each of `m` subintervals into `n` equal pieces yields the `m * n` midpoint sum. -/
lemma riemannSum_mul_subdiv (f : ℝ → ℝ) (a b : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    riemannSum f a b (m - 1) - riemannSum f a b (m * n - 1) =
      ((b - a) / ((m : ℝ) * (n : ℝ))) *
        ∑ i : Fin m, ∑ j : Fin n,
          (f (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (m : ℝ)) -
           f (a + (((i : ℕ) * n + (j : ℕ) : ℕ) + 1 / 2) * (b - a) / ((m : ℝ) * (n : ℝ)))) := by
  unfold riemannSum
  have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_one]; ring
  have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
  have hmn_cast : ((m * n - 1 : ℕ) : ℝ) + 1 = (m : ℝ) * (n : ℝ) := by
    rw [Nat.cast_sub hmn_pos, Nat.cast_one, Nat.cast_mul]; ring
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hm_cast, hmn_cast]
  have h1 : (∑ k : Fin (m - 1 + 1), f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / (m : ℝ))) =
      ∑ i : Fin m, f (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (m : ℝ)) := by
    refine Finset.sum_equiv (finCongr (by omega)) (by simp) fun k _ => ?_
    simp
  have h2 : (∑ k : Fin (m * n - 1 + 1),
        f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((m : ℝ) * (n : ℝ)))) =
      ∑ i : Fin m, ∑ j : Fin n,
        f (a + ((((i : ℕ) * n + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((m : ℝ) * (n : ℝ))) := by
    symm
    let e : Fin m × Fin n ≃ Fin (m * n - 1 + 1) :=
      finProdFinEquiv.trans (finCongr (by omega : m * n = m * n - 1 + 1))
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_equiv e (by simp) fun p _ => ?_
    have hval : ((e p : Fin (m * n - 1 + 1)) : ℕ) = (p.1 : ℕ) * n + (p.2 : ℕ) := by
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk]
      ring
    rw [hval]
  rw [h1, h2]
  have h1' : (b - a) / (m : ℝ) * ∑ i : Fin m, f (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (m : ℝ)) =
      (b - a) / ((m : ℝ) * (n : ℝ)) *
        ∑ i : Fin m, ∑ _j : Fin n, f (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (m : ℝ)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    rw [← mul_assoc]
    congr 1; field_simp [hm_ne, hn_ne]
  rw [h1', ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_sub_distrib _ _).symm

/-- Every continuous function on `[a, b]` (`a ≤ b`) is Riemann integrable. -/
theorem rIntegrable_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) : RIntegrable f a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨0, hasRInt_self f a⟩
  have hba : 0 < b - a := sub_pos.mpr hlt
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (3 * (b - a))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N, fun m' hm' n' hn' => ?_⟩
  set m := m' + 1
  set n := n' + 1
  have hm : 0 < m := Nat.succ_pos m'
  have hn : 0 < n := Nat.succ_pos n'
  have hstep : ∀ p q : ℕ, 0 < p → 0 < q → (b - a) / (p : ℝ) < δ →
      |riemannSum f a b (p - 1) - riemannSum f a b (p * q - 1)| ≤ ε / 3 := by
    intro p q hp hq hpδ
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [riemannSum_mul_subdiv f a b hp hq, abs_mul, abs_of_nonneg (by positivity)]
    have hpt_bd : ∀ (i : Fin p) (j : Fin q),
        |f (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (p : ℝ)) -
         f (a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((p : ℝ) * (q : ℝ)))| ≤
          ε / (3 * (b - a)) := by
      intro i j
      set x₁ := a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (p : ℝ)
      set x₂ := a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((p : ℝ) * (q : ℝ))
      have hx₁ : x₁ ∈ Set.Icc a b := by
        have h1 := midpoint_mem_Icc hab (p - 1) ⟨i.1, by omega⟩
        have hpc : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]; ring
        simpa [x₁, hpc] using h1
      have hx₂ : x₂ ∈ Set.Icc a b := by
        have hlt_pq : i.1 * q + j.1 < p * q := by
          have hi : i.1 + 1 ≤ p := i.2
          have hj : j.1 < q := j.2
          nlinarith
        have h1 := midpoint_mem_Icc hab (p * q - 1) ⟨i.1 * q + j.1, by omega⟩
        have hpqc : ((p * q - 1 : ℕ) : ℝ) + 1 = (p : ℝ) * (q : ℝ) := by
          rw [Nat.cast_sub (Nat.mul_pos hp hq), Nat.cast_one, Nat.cast_mul]; ring
        simpa [x₂, hpqc] using h1
      have hdist : dist x₁ x₂ < δ := by
        rw [Real.dist_eq]
        have hdiff : x₁ - x₂ = (((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)) * ((b - a) / (p : ℝ)) := by
          dsimp only [x₁, x₂]
          rw [Nat.cast_add, Nat.cast_mul]
          field_simp [hp_pos.ne', hq_pos.ne']; ring
        rw [hdiff, abs_mul, abs_of_pos (div_pos hba hp_pos)]
        have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
        have hcoef : |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| ≤ 1 := by
          rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos, abs_le]
          constructor <;> linarith
        calc |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| * ((b - a) / (p : ℝ))
            ≤ 1 * ((b - a) / (p : ℝ)) := mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = (b - a) / (p : ℝ) := one_mul _
          _ < δ := hpδ
      exact (hδ_prop x₁ hx₁ x₂ hx₂ hdist).le
    calc (b - a) / ((p : ℝ) * (q : ℝ)) * |∑ i : Fin p, ∑ j : Fin q, _|
        ≤ (b - a) / ((p : ℝ) * (q : ℝ)) * ∑ i : Fin p, |∑ j : Fin q, _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (b - a) / ((p : ℝ) * (q : ℝ)) * ∑ i : Fin p, ∑ j : Fin q, |_| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
            (by positivity)
      _ ≤ (b - a) / ((p : ℝ) * (q : ℝ)) * ∑ _i : Fin p, ∑ _j : Fin q, (ε / (3 * (b - a))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hpt_bd i j) (by positivity)
      _ = ε / 3 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hp_pos.ne', hq_pos.ne', hba.ne']
  have hmδ : (b - a) / (m : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm)]
    have h1 : (N : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : N < m)
    have h2 : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have hnδ : (b - a) / (n : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)]
    have h1 : (N : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N < n)
    have h2 : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    nlinarith
  have hA := hstep m n hm hn hmδ
  have hB := hstep n m hn hm hnδ
  rw [Nat.mul_comm n m] at hB
  rw [Real.dist_eq]
  have hm'eq : m - 1 = m' := by omega
  have hn'eq : n - 1 = n' := by omega
  rw [hm'eq] at hA; rw [hn'eq] at hB
  have htri : |riemannSum f a b m' - riemannSum f a b n'| ≤
      |riemannSum f a b m' - riemannSum f a b (m * n - 1)| +
        |riemannSum f a b n' - riemannSum f a b (m * n - 1)| := by
    have : riemannSum f a b m' - riemannSum f a b n' =
        (riemannSum f a b m' - riemannSum f a b (m * n - 1)) -
          (riemannSum f a b n' - riemannSum f a b (m * n - 1)) := by ring
    rw [this]; exact abs_sub _ _
  linarith

/-- Product of a monotone function and a continuous function on `[a, b]` is Riemann integrable. -/
theorem rIntegrable_mono_mul_continuousOn {F g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : MonotoneOn F (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    RIntegrable (fun x => F x * g x) a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨0, hasRInt_self _ a⟩
  have hba : 0 < b - a := sub_pos.mpr hlt
  have huc : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  -- Uniform bounds on |F| and |g| on [a, b]
  have hFbd : ∃ MF > 0, ∀ x ∈ Set.Icc a b, |F x| ≤ MF := by
    refine ⟨max |F a| |F b| + 1, by positivity, fun x hx => ?_⟩
    have h1 : F a ≤ F x := hF ⟨le_rfl, hab⟩ hx hx.1
    have h2 : F x ≤ F b := hF hx ⟨hab, le_rfl⟩ hx.2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (F a), le_max_left |F a| |F b|]
    · linarith [le_abs_self (F b), le_max_right |F a| |F b|]
  obtain ⟨MF, hMF_pos, hMF⟩ := hFbd
  obtain ⟨Mg_raw, hMg_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set Mg : ℝ := max Mg_raw 0 + 1
  have hMg_pos : 0 < Mg := by positivity
  have hMg : ∀ x ∈ Set.Icc a b, |g x| ≤ Mg := fun x hx => by
    have h := hMg_raw x hx
    rw [Real.norm_eq_abs] at h
    linarith [le_max_left Mg_raw 0]
  have hvar_nn : 0 ≤ F b - F a := sub_nonneg.mpr (hF ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (6 * MF * (b - a))) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((b - a) / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (6 * Mg * (F b - F a + 1) * (b - a) / ε)
  refine ⟨max N₁ N₂, fun m' hm' n' hn' => ?_⟩
  set m := m' + 1
  set n := n' + 1
  have hm : 0 < m := Nat.succ_pos m'
  have hn : 0 < n := Nat.succ_pos n'
  have hstep : ∀ p q : ℕ, 0 < p → 0 < q → (b - a) / (p : ℝ) < δ →
      6 * Mg * (F b - F a + 1) * (b - a) / ε < (p : ℝ) →
      |riemannSum (fun x => F x * g x) a b (p - 1) -
        riemannSum (fun x => F x * g x) a b (p * q - 1)| ≤ ε / 3 := by
    intro p q hp hq hpδ hpM
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [riemannSum_mul_subdiv (fun x => F x * g x) a b hp hq, abs_mul, abs_of_nonneg (by positivity)]
    let t : ℕ → ℝ := fun i => a + (i : ℝ) * (b - a) / (p : ℝ)
    have ht_mem : ∀ i ≤ p, t i ∈ Set.Icc a b := fun i hi => by
      constructor
      · dsimp only [t]; linarith [show 0 ≤ (i : ℝ) * (b - a) / (p : ℝ) by positivity]
      · dsimp only [t]
        have hi' : (i : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hi
        have : (i : ℝ) * (b - a) / (p : ℝ) ≤ b - a := by rw [div_le_iff₀ hp_pos]; nlinarith
        linarith
    have hpt_bd : ∀ (i : Fin p) (j : Fin q),
        |F (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (p : ℝ)) *
          g (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (p : ℝ)) -
         F (a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((p : ℝ) * (q : ℝ))) *
          g (a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((p : ℝ) * (q : ℝ)))| ≤
          MF * (ε / (6 * MF * (b - a))) + Mg * (F (t (i.1 + 1)) - F (t i.1)) := by
      intro i j
      set x₁ := a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / (p : ℝ)
      set x₂ := a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / ((p : ℝ) * (q : ℝ))
      have hx₁_sub : t i.1 ≤ x₁ ∧ x₁ ≤ t (i.1 + 1) := by
        dsimp only [t, x₁]; rw [Nat.cast_add, Nat.cast_one]
        constructor <;> rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hp_pos] <;> nlinarith
      have hx₂_sub : t i.1 ≤ x₂ ∧ x₂ ≤ t (i.1 + 1) := by
        have hcast : (((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) = ((i : ℕ) : ℝ) * (q : ℝ) + ((j : ℕ) : ℝ) := by
          push_cast; rfl
        dsimp only [t, x₂]; rw [hcast, Nat.cast_add, Nat.cast_one]
        have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
        have hbp : 0 < (b - a) * (p : ℝ) := mul_pos hba hp_pos
        constructor
        · rw [add_le_add_iff_left, div_le_div_iff₀ hp_pos (by positivity)]
          have h1 : ((i : ℕ) : ℝ) * (q : ℝ) ≤ ((i : ℕ) : ℝ) * (q : ℝ) + ((j : ℕ) : ℝ) + 1 / 2 := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hbp.le
          linarith
        · rw [add_le_add_iff_left, div_le_div_iff₀ (by positivity) hp_pos]
          have h1 : ((i : ℕ) : ℝ) * (q : ℝ) + ((j : ℕ) : ℝ) + 1 / 2 ≤ (((i : ℕ) : ℝ) + 1) * (q : ℝ) := by linarith
          have h2 := mul_le_mul_of_nonneg_right h1 hbp.le
          linarith
      have hx₁ : x₁ ∈ Set.Icc a b :=
        ⟨(ht_mem i.1 i.isLt.le).1.trans hx₁_sub.1, hx₁_sub.2.trans (ht_mem (i.1 + 1) i.isLt).2⟩
      have hx₂ : x₂ ∈ Set.Icc a b :=
        ⟨(ht_mem i.1 i.isLt.le).1.trans hx₂_sub.1, hx₂_sub.2.trans (ht_mem (i.1 + 1) i.isLt).2⟩
      have hdist : dist x₁ x₂ < δ := by
        rw [Real.dist_eq]
        have hwidth : t (i.1 + 1) - t i.1 = (b - a) / (p : ℝ) := by
          dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]; field_simp [hp_pos.ne']; ring
        have habs : |x₁ - x₂| ≤ (b - a) / (p : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        exact habs.trans_lt hpδ
      have hg_diff : |g x₁ - g x₂| ≤ ε / (6 * MF * (b - a)) := (hδ_prop x₁ hx₁ x₂ hx₂ hdist).le
      have hF_diff_nn : 0 ≤ F (t (i.1 + 1)) - F (t i.1) := by
        have ht_le : t i.1 ≤ t (i.1 + 1) := hx₁_sub.1.trans hx₁_sub.2
        exact sub_nonneg.mpr (hF (ht_mem i.1 i.isLt.le) (ht_mem (i.1 + 1) i.isLt) ht_le)
      have hF_diff : |F x₁ - F x₂| ≤ F (t (i.1 + 1)) - F (t i.1) := by
        have h1 : F (t i.1) ≤ F x₁ := hF (ht_mem i.1 i.isLt.le) hx₁ hx₁_sub.1
        have h2 : F x₁ ≤ F (t (i.1 + 1)) := hF hx₁ (ht_mem (i.1 + 1) i.isLt) hx₁_sub.2
        have h3 : F (t i.1) ≤ F x₂ := hF (ht_mem i.1 i.isLt.le) hx₂ hx₂_sub.1
        have h4 : F x₂ ≤ F (t (i.1 + 1)) := hF hx₂ (ht_mem (i.1 + 1) i.isLt) hx₂_sub.2
        rw [abs_le]; constructor <;> linarith
      have hsplit : F x₁ * g x₁ - F x₂ * g x₂ = F x₁ * (g x₁ - g x₂) + (F x₁ - F x₂) * g x₂ := by ring
      rw [hsplit]
      calc |F x₁ * (g x₁ - g x₂) + (F x₁ - F x₂) * g x₂|
          ≤ |F x₁ * (g x₁ - g x₂)| + |(F x₁ - F x₂) * g x₂| := abs_add_le _ _
        _ = |F x₁| * |g x₁ - g x₂| + |F x₁ - F x₂| * |g x₂| := by rw [abs_mul, abs_mul]
        _ ≤ MF * (ε / (6 * MF * (b - a))) + (F (t (i.1 + 1)) - F (t i.1)) * Mg :=
            add_le_add (mul_le_mul (hMF x₁ hx₁) hg_diff (abs_nonneg _) hMF_pos.le)
              (mul_le_mul hF_diff (hMg x₂ hx₂) (abs_nonneg _) hF_diff_nn)
        _ = MF * (ε / (6 * MF * (b - a))) + Mg * (F (t (i.1 + 1)) - F (t i.1)) := by ring
    have htele : ∑ i : Fin p, (F (t (i.1 + 1)) - F (t i.1)) = F b - F a := by
      have h1 : ∑ i : Fin p, (F (t (i.1 + 1)) - F (t i.1)) =
          ∑ i ∈ Finset.range p, (F (t (i + 1)) - F (t i)) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => F (t (i + 1)) - F (t i)) p]
      rw [h1, Finset.sum_range_sub (fun i => F (t i)) p]
      have ht0 : t 0 = a := by simp [t]
      have htp : t p = b := by dsimp only [t]; field_simp [hp_pos.ne']; ring
      rw [ht0, htp]
    calc (b - a) / ((p : ℝ) * (q : ℝ)) * |∑ i : Fin p, ∑ j : Fin q, _|
        ≤ (b - a) / ((p : ℝ) * (q : ℝ)) * ∑ i : Fin p, ∑ j : Fin q, |_| := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)
      _ ≤ (b - a) / ((p : ℝ) * (q : ℝ)) *
            ∑ i : Fin p, ∑ _j : Fin q,
              (MF * (ε / (6 * MF * (b - a))) + Mg * (F (t (i.1 + 1)) - F (t i.1))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => hpt_bd i j) (by positivity)
      _ = ε / 6 + Mg * (F b - F a) * ((b - a) / (p : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, htele]
          field_simp [hp_pos.ne', hq_pos.ne', hMF_pos.ne', hba.ne']
      _ ≤ ε / 6 + ε / 6 := by
          have hsec : Mg * (F b - F a) * ((b - a) / (p : ℝ)) ≤ ε / 6 := by
            have h1 : 6 * Mg * (F b - F a + 1) * (b - a) < (p : ℝ) * ε := (div_lt_iff₀ hε).mp hpM
            have h2 : Mg * (F b - F a) * (b - a) ≤ (p : ℝ) * (ε / 6) := by nlinarith
            rw [mul_div_assoc', div_le_iff₀ hp_pos]; linarith
          linarith
      _ = ε / 3 := by ring
  have hmδ : (b - a) / (m : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hm)]
    have h1 : (N₁ : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : N₁ < m)
    have h2 : b - a < (N₁ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₁
    nlinarith
  have hnδ : (b - a) / (n : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn)]
    have h1 : (N₁ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₁ < n)
    have h2 : b - a < (N₁ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₁
    nlinarith
  have hmM : 6 * Mg * (F b - F a + 1) * (b - a) / ε < (m : ℝ) :=
    hN₂.trans (by exact_mod_cast (by omega : N₂ < m))
  have hnM : 6 * Mg * (F b - F a + 1) * (b - a) / ε < (n : ℝ) :=
    hN₂.trans (by exact_mod_cast (by omega : N₂ < n))
  have hA := hstep m n hm hn hmδ hmM
  have hB := hstep n m hn hm hnδ hnM
  rw [Nat.mul_comm n m] at hB
  rw [Real.dist_eq]
  have hm'eq : m - 1 = m' := by omega
  have hn'eq : n - 1 = n' := by omega
  rw [hm'eq] at hA; rw [hn'eq] at hB
  have htri : |riemannSum (fun x => F x * g x) a b m' - riemannSum (fun x => F x * g x) a b n'| ≤
      |riemannSum (fun x => F x * g x) a b m' - riemannSum (fun x => F x * g x) a b (m * n - 1)| +
        |riemannSum (fun x => F x * g x) a b n' - riemannSum (fun x => F x * g x) a b (m * n - 1)| := by
    have : riemannSum (fun x => F x * g x) a b m' - riemannSum (fun x => F x * g x) a b n' =
        (riemannSum (fun x => F x * g x) a b m' - riemannSum (fun x => F x * g x) a b (m * n - 1)) -
          (riemannSum (fun x => F x * g x) a b n' - riemannSum (fun x => F x * g x) a b (m * n - 1)) := by ring
    rw [this]; exact abs_sub _ _
  linarith

/-- Exact grid-point splitting identity for midpoint Riemann sums. -/
lemma riemannSum_grid_split (f : ℝ → ℝ) {a b : ℝ} {M k N : ℕ} (hk : 0 < k) (hkM : k < M) (hN : 0 < N) :
    let c := a + (k : ℝ) / (M : ℝ) * (b - a)
    riemannSum f a b (M * N - 1) =
      riemannSum f a c (k * N - 1) + riemannSum f c b ((M - k) * N - 1) := by
  intro c
  have hM : 0 < M := lt_trans hk hkM
  have hMk : 0 < M - k := Nat.sub_pos_of_lt hkM
  have hMN : 0 < M * N := Nat.mul_pos hM hN
  have hkN : 0 < k * N := Nat.mul_pos hk hN
  have hMkN : 0 < (M - k) * N := Nat.mul_pos hMk hN
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hMk_ne : ((M - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMk.ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold riemannSum
  have hcMN : ((M * N - 1 : ℕ) : ℝ) + 1 = (M : ℝ) * (N : ℝ) := by
    rw [Nat.cast_sub hMN, Nat.cast_one, Nat.cast_mul]; ring
  have hckN : ((k * N - 1 : ℕ) : ℝ) + 1 = (k : ℝ) * (N : ℝ) := by
    rw [Nat.cast_sub hkN, Nat.cast_one, Nat.cast_mul]; ring
  have hcMkN : (((M - k) * N - 1 : ℕ) : ℝ) + 1 = ((M - k : ℕ) : ℝ) * (N : ℝ) := by
    rw [Nat.cast_sub hMkN, Nat.cast_one, Nat.cast_mul]; ring
  rw [hcMN, hckN, hcMkN]
  have hstep1 : (c - a) / ((k : ℝ) * (N : ℝ)) = (b - a) / ((M : ℝ) * (N : ℝ)) := by
    dsimp only [c]; field_simp [hM_ne, hk_ne, hN_ne]; ring
  have hstep2 : (b - c) / (((M - k : ℕ) : ℝ) * (N : ℝ)) = (b - a) / ((M : ℝ) * (N : ℝ)) := by
    dsimp only [c]
    have hsub : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hkM.le
    rw [hsub]; field_simp [hM_ne, hN_ne, show (M : ℝ) - (k : ℝ) ≠ 0 by linarith [show (k : ℝ) < (M : ℝ) by exact_mod_cast hkM]]
    ring
  rw [hstep1, hstep2, ← mul_add]
  congr 1
  -- Split Fin (M*N) into Fin (k*N) and Fin ((M-k)*N)
  have htot : M * N - 1 + 1 = k * N + (M - k) * N := by
    have : k * N + (M - k) * N = M * N := by rw [← Nat.add_mul, Nat.add_sub_of_le hkM.le]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (a + ((j : ℝ) + 1 / 2) * (b - a) / ((M : ℝ) * (N : ℝ))))
        (M * N - 1 + 1), htot, Finset.sum_range_add]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (a + ((j : ℝ) + 1 / 2) * (c - a) / ((k : ℝ) * (N : ℝ))))
          (k * N - 1 + 1), show k * N - 1 + 1 = k * N by omega]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; dsimp only [c]; field_simp [hM_ne, hk_ne, hN_ne]; ring
  · rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (c + ((j : ℝ) + 1 / 2) * (b - c) / (((M - k : ℕ) : ℝ) * (N : ℝ))))
          ((M - k) * N - 1 + 1), show (M - k) * N - 1 + 1 = (M - k) * N by omega]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; dsimp only [c]
    have hsub : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hkM.le
    rw [Nat.cast_add, Nat.cast_mul, hsub]
    field_simp [hM_ne, hN_ne, show (M : ℝ) - (k : ℝ) ≠ 0 by linarith [show (k : ℝ) < (M : ℝ) by exact_mod_cast hkM]]
    ring

/-- Interval additivity at rational grid points for any Riemann-integrable function. -/
lemma rInt_grid_split {f : ℝ → ℝ} {a b : ℝ} {M k : ℕ} (hk : 0 < k) (hkM : k < M)
    (h1 : RIntegrable f a (a + (k : ℝ) / (M : ℝ) * (b - a)))
    (h2 : RIntegrable f (a + (k : ℝ) / (M : ℝ) * (b - a)) b)
    (hab : RIntegrable f a b) :
    rInt a (a + (k : ℝ) / (M : ℝ) * (b - a)) f +
      rInt (a + (k : ℝ) / (M : ℝ) * (b - a)) b f = rInt a b f := by
  set c := a + (k : ℝ) / (M : ℝ) * (b - a)
  have hM : 0 < M := lt_trans hk hkM
  have hMk : 0 < M - k := Nat.sub_pos_of_lt hkM
  have t0 : Tendsto (fun N : ℕ => riemannSum f a b (M * (N + 1) - 1)) atTop (𝓝 (rInt a b f)) :=
    (hasRInt_rInt hab).comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun N hN => by
      have : M * (N + 1) ≥ N + 1 := Nat.le_mul_of_pos_left _ hM; omega⟩)
  have t1 : Tendsto (fun N : ℕ => riemannSum f a c (k * (N + 1) - 1)) atTop (𝓝 (rInt a c f)) :=
    (hasRInt_rInt h1).comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun N hN => by
      have : k * (N + 1) ≥ N + 1 := Nat.le_mul_of_pos_left _ hk; omega⟩)
  have t2 : Tendsto (fun N : ℕ => riemannSum f c b ((M - k) * (N + 1) - 1)) atTop (𝓝 (rInt c b f)) :=
    (hasRInt_rInt h2).comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun N hN => by
      have : (M - k) * (N + 1) ≥ N + 1 := Nat.le_mul_of_pos_left _ hMk; omega⟩)
  have heq : (fun N : ℕ => riemannSum f a b (M * (N + 1) - 1)) =
      fun N : ℕ => riemannSum f a c (k * (N + 1) - 1) + riemannSum f c b ((M - k) * (N + 1) - 1) := by
    ext N; exact riemannSum_grid_split f hk hkM (Nat.succ_pos N)
  rw [heq] at t0
  exact tendsto_nhds_unique (t1.add t2) t0

private lemma mono_shift_sum_le {F : ℝ → ℝ} {a b L U MF : ℝ} (n : ℕ)
    (hF : MonotoneOn F (Set.Icc a b)) (hMF_pos : 0 < MF) (hMF : ∀ x ∈ Set.Icc a b, |F x| ≤ MF)
    (haL : a < L) (hLU : L ≤ U) (hUb : U ≤ b) :
    ∑ j : Fin (n + 1),
        (F (a + (((j : ℕ) : ℝ) + 1 / 2) * (U - a) / ((n : ℝ) + 1)) -
         F (a + (((j : ℕ) : ℝ) + 1 / 2) * (L - a) / ((n : ℝ) + 1))) ≤
      (2 * MF) * (2 * (((n : ℝ) + 1) * (U - L) / (L - a) + 1)) := by
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hLa_pos : 0 < L - a := sub_pos.mpr haL
  have hUL_nn : 0 ≤ U - L := sub_nonneg.mpr hLU
  let pt : ℝ → Fin (n + 1) → ℝ := fun u j => a + (((j : ℕ) : ℝ) + 1 / 2) * (u - a) / N
  have hpt_mem : ∀ u, a ≤ u → u ≤ b → ∀ j : Fin (n + 1), pt u j ∈ Set.Icc a b := by
    intro u hau hub j
    dsimp only [pt]
    have hj_nn : (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 / 2 := by positivity
    have hj_le : ((j : ℕ) : ℝ) + 1 / 2 ≤ N := by
      have : ((j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      dsimp only [N]; linarith
    constructor
    · linarith [show (0 : ℝ) ≤ (((j : ℕ) : ℝ) + 1 / 2) * (u - a) / N by
        exact div_nonneg (mul_nonneg hj_nn (sub_nonneg.mpr hau)) hN_pos.le]
    · have h1 : (((j : ℕ) : ℝ) + 1 / 2) * (u - a) / N ≤ u - a := by
        rw [div_le_iff₀ hN_pos]; nlinarith
      linarith
  set r : ℕ := Nat.ceil (N * (U - L) / (L - a))
  have hr_ge : N * (U - L) / (L - a) ≤ (r : ℝ) := Nat.le_ceil _
  have hr_le : (r : ℝ) ≤ N * (U - L) / (L - a) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hmono_pt : ∀ j : Fin (n + 1), ∀ (hj : j.1 + r < n + 1),
      pt U j ≤ pt L ⟨j.1 + r, hj⟩ := by
    intro j hj
    dsimp only [pt]
    rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hN_pos, Nat.cast_add]
    have h1 : (r : ℝ) * (L - a) ≥ N * (U - L) := (div_le_iff₀ hLa_pos).mp hr_ge
    have hj_le : ((j : ℕ) : ℝ) + 1 / 2 ≤ N := by
      have : ((j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      dsimp only [N]; linarith
    nlinarith
  have hLU_mem : ∀ j : Fin (n + 1), pt L j ∈ Set.Icc a b ∧ pt U j ∈ Set.Icc a b := fun j =>
    ⟨hpt_mem L haL.le (hLU.trans hUb) j, hpt_mem U (haL.le.trans hLU) hUb j⟩
  have hsum_split : ∑ j : Fin (n + 1), (F (pt U j) - F (pt L j)) ≤
      ∑ j : Fin (n + 1), (if hj : j.1 + r < n + 1 then F (pt L ⟨j.1 + r, hj⟩) - F (pt L j) else 2 * MF) := by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · have hle := hF (hLU_mem j).2 (hLU_mem ⟨j.1 + r, hj⟩).1 (hmono_pt j hj)
      linarith
    · have h1 := hMF _ (hLU_mem j).2
      have h2 := hMF _ (hLU_mem j).1
      linarith [le_abs_self (F (pt U j)), neg_abs_le (F (pt L j))]
  have htele_bd : ∑ j : Fin (n + 1), (if hj : j.1 + r < n + 1 then F (pt L ⟨j.1 + r, hj⟩) - F (pt L j) else 2 * MF) ≤
      4 * MF * (r : ℝ) := by
    by_cases hrn : n + 1 ≤ r
    · have hle : ∑ j : Fin (n + 1), (if hj : j.1 + r < n + 1 then F (pt L ⟨j.1 + r, hj⟩) - F (pt L j) else 2 * MF) ≤
          ∑ _j : Fin (n + 1), (2 * MF) := Finset.sum_le_sum fun j _ => by
        split_ifs with hj
        · omega
        · exact le_rfl
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hrn' : ((n + 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hrn
      nlinarith
    · push_neg at hrn
      let G : ℕ → ℝ := fun k => if hk : k < n + 1 then F (pt L ⟨k, hk⟩) else 0
      have hG_bd : ∀ k < n + 1, |G k| ≤ MF := fun k hk => by
        simp only [G, dif_pos hk]; exact hMF _ (hLU_mem ⟨k, hk⟩).1
      have htele_r : ∑ k ∈ Finset.range (n + 1 - r), (G (k + r) - G k) =
          (∑ k ∈ Finset.range r, G (n + 1 - r + k)) - ∑ k ∈ Finset.range r, G k := by
        set m := n + 1 - r
        have h1 : (∑ k ∈ Finset.range m, G (k + r)) + ∑ k ∈ Finset.range r, G k =
            ∑ k ∈ Finset.range (r + m), G k := by
          rw [add_comm, Finset.sum_range_add]
          congr 1; exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
        have h2 : (∑ k ∈ Finset.range m, G k) + ∑ k ∈ Finset.range r, G (m + k) =
            ∑ k ∈ Finset.range (m + r), G k := by
          rw [Finset.sum_range_add]
        rw [Nat.add_comm r m] at h1
        rw [Finset.sum_sub_distrib]; linarith
      let T : ℕ → ℝ := fun k =>
        if hk : k < n + 1 then
          if hj : k + r < n + 1 then F (pt L ⟨k + r, hj⟩) - F (pt L ⟨k, hk⟩) else 2 * MF
        else 0
      have hrew2 : ∑ j : Fin (n + 1), (if hj : j.1 + r < n + 1 then F (pt L ⟨j.1 + r, hj⟩) - F (pt L j) else 2 * MF) =
          (∑ k ∈ Finset.range (n + 1 - r), (G (k + r) - G k)) + (r : ℝ) * (2 * MF) := by
        have hstep : ∑ j : Fin (n + 1), (if hj : j.1 + r < n + 1 then F (pt L ⟨j.1 + r, hj⟩) - F (pt L j) else 2 * MF) =
            ∑ k ∈ Finset.range (n + 1), T k := by
          rw [← Fin.sum_univ_eq_sum_range T (n + 1)]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [T, dif_pos j.isLt]
        have hadd_n : ∑ k ∈ Finset.range (n + 1), T k =
            (∑ k ∈ Finset.range (n + 1 - r), T k) + ∑ k ∈ Finset.range r, T (n + 1 - r + k) := by
          conv_lhs => rw [show n + 1 = (n + 1 - r) + r by omega]
          exact Finset.sum_range_add T (n + 1 - r) r
        rw [hstep, hadd_n]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hk1 : k < n + 1 - r := Finset.mem_range.mp hk
          have hk2 : k < n + 1 := by omega
          have hk3 : k + r < n + 1 := by omega
          simp only [T, G, dif_pos hk2, dif_pos hk3]
        · have htail_eq : ∑ x ∈ Finset.range r, T (n + 1 - r + x) = ∑ _x ∈ Finset.range r, (2 * MF) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx' : x < r := Finset.mem_range.mp hx
            have hk2 : n + 1 - r + x < n + 1 := by omega
            have hk3 : ¬ (n + 1 - r + x + r < n + 1) := by omega
            simp only [T, dif_pos hk2, dif_neg hk3]
          rw [htail_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hrew2, htele_r]
      have hs1 : ∑ k ∈ Finset.range r, G (n + 1 - r + k) ≤ (r : ℝ) * MF := by
        calc ∑ k ∈ Finset.range r, G (n + 1 - r + k) ≤ ∑ _k ∈ Finset.range r, MF :=
              Finset.sum_le_sum fun k hk => (le_abs_self _).trans
                (hG_bd (n + 1 - r + k) (by have := Finset.mem_range.mp hk; omega))
          _ = (r : ℝ) * MF := by simp
      have hs2 : -(r : ℝ) * MF ≤ ∑ k ∈ Finset.range r, G k := by
        calc -(r : ℝ) * MF = ∑ _k ∈ Finset.range r, (-MF) := by simp
          _ ≤ ∑ k ∈ Finset.range r, G k := Finset.sum_le_sum fun k hk => by
              have h := hG_bd k (lt_trans (Finset.mem_range.mp hk) hrn)
              linarith [neg_abs_le (G k)]
      linarith
  calc ∑ j : Fin (n + 1), (F (pt U j) - F (pt L j)) ≤ 4 * MF * (r : ℝ) := hsum_split.trans htele_bd
    _ ≤ 4 * MF * (N * (U - L) / (L - a) + 1) := by gcongr
    _ = (2 * MF) * (2 * (N * (U - L) / (L - a) + 1)) := by ring

/-- Continuity of endpoint integration for `F * g` (`F` monotone, `g` continuous) by telescoping shift. -/
lemma rInt_mono_mul_cont_right {F g : ℝ → ℝ} {a b c : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hF : MonotoneOn F (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    Tendsto (fun x => rInt a x (fun t => F t * g t)) (𝓝[Set.Icc a b] c)
      (𝓝 (rInt a c (fun t => F t * g t))) := by
  have hab : a ≤ b := hac.le.trans hcb
  have huc : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  have hFbd : ∃ MF > 0, ∀ x ∈ Set.Icc a b, |F x| ≤ MF := by
    refine ⟨max |F a| |F b| + 1, by positivity, fun x hx => ?_⟩
    have h1 : F a ≤ F x := hF ⟨le_rfl, hab⟩ hx hx.1
    have h2 : F x ≤ F b := hF hx ⟨hab, le_rfl⟩ hx.2
    rw [abs_le]; constructor <;> linarith [neg_abs_le (F a), le_abs_self (F b),
      le_max_left |F a| |F b|, le_max_right |F a| |F b|]
  obtain ⟨MF, hMF_pos, hMF⟩ := hFbd
  obtain ⟨Mg_raw, hMg_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set Mg : ℝ := max Mg_raw 0 + 1
  have hMg_pos : 0 < Mg := by positivity
  have hMg : ∀ x ∈ Set.Icc a b, |g x| ≤ Mg := fun x hx => by
    have h := hMg_raw x hx; rw [Real.norm_eq_abs] at h; linarith [le_max_left Mg_raw 0]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hba1 : 0 < b - a + 1 := by linarith
  obtain ⟨δg, hδg, hδg_prop⟩ := huc (ε / (4 * MF * (b - a + 1))) (by positivity)
  set η : ℝ := min ((c - a) / 2) (min δg (min (ε / (4 * MF * Mg + 1)) (ε / (12 * Mg * MF + 1))))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min hδg (lt_min (by positivity) (by positivity)))
  refine ⟨η, hη_pos, fun x hx_mem hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hxa : (c - a) / 2 ≤ x - a := by
    have : |x - c| < (c - a) / 2 := hdist.trans_le (min_le_left _ _)
    linarith [(abs_lt.mp this).1]
  have hxa_pos : 0 < x - a := by linarith
  have hax_le : a ≤ x := by linarith
  have hxc_δ : |x - c| < δg := hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxc_1 : |x - c| < ε / (4 * MF * Mg + 1) :=
    hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hxc_2 : |x - c| < ε / (12 * Mg * MF + 1) :=
    hdist.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hIx : HasRInt (fun t => F t * g t) a x (rInt a x (fun t => F t * g t)) :=
    hasRInt_rInt (rIntegrable_mono_mul_continuousOn hax_le
      (hF.mono (Set.Icc_subset_Icc_right hx_mem.2)) (hg.mono (Set.Icc_subset_Icc_right hx_mem.2)))
  have hIc : HasRInt (fun t => F t * g t) a c (rInt a c (fun t => F t * g t)) :=
    hasRInt_rInt (rIntegrable_mono_mul_continuousOn hac.le
      (hF.mono (Set.Icc_subset_Icc_right hcb)) (hg.mono (Set.Icc_subset_Icc_right hcb)))
  -- Bound |riemannSum a x n - riemannSum a c n| for large n via telescoping shift
  set L : ℝ := min x c
  set U : ℝ := max x c
  have hLa : (c - a) / 2 ≤ L - a := by
    show (c - a) / 2 ≤ min x c - a
    rcases le_total x c with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hLa_pos : 0 < L - a := by linarith
  have haL_le : a ≤ L := by linarith
  have hUL : U - L = |x - c| := by
    dsimp only [U, L]
    rcases le_total x c with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
  have hbound : ∀ n : ℕ,
      |riemannSum (fun t => F t * g t) a x n - riemannSum (fun t => F t * g t) a c n| ≤
        MF * Mg * |x - c| + (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
          Mg * (2 * MF) * (2 * |x - c| + 2 * (L - a) / ((n : ℝ) + 1)) := by
    intro n
    set N : ℝ := (n : ℝ) + 1
    have hN_pos : 0 < N := by positivity
    let pt : ℝ → Fin (n + 1) → ℝ := fun u j => a + (((j : ℕ) : ℝ) + 1 / 2) * (u - a) / N
    have hpt_mem : ∀ u, a ≤ u → u ≤ b → ∀ j : Fin (n + 1), pt u j ∈ Set.Icc a b := fun u hau hub j =>
      Set.Icc_subset_Icc_right hub (midpoint_mem_Icc hau n j)
    -- Split riemannSum a x n - riemannSum a c n
    have hdiff_eq : riemannSum (fun t => F t * g t) a x n - riemannSum (fun t => F t * g t) a c n =
        ((x - c) / N) * (∑ j : Fin (n + 1), F (pt (if x ≥ c then x else c) j) * g (pt (if x ≥ c then x else c) j)) +
        ((L - a) / N) * (∑ j : Fin (n + 1), (F (pt x j) * g (pt x j) - F (pt c j) * g (pt c j))) := by
      unfold riemannSum
      change ((x - a) / N) * ∑ j, F (pt x j) * g (pt x j) - ((c - a) / N) * ∑ j, F (pt c j) * g (pt c j) = _
      by_cases hxc : x ≥ c
      · rw [if_pos hxc, show L = c from min_eq_right hxc, Finset.sum_sub_distrib]; ring
      · push_neg at hxc
        rw [if_neg (not_le.mpr hxc), show L = x from min_eq_left hxc.le, Finset.sum_sub_distrib]; ring
    rw [hdiff_eq]
    have hterm1 : |((x - c) / N) * ∑ j : Fin (n + 1),
        F (pt (if x ≥ c then x else c) j) * g (pt (if x ≥ c then x else c) j)| ≤ MF * Mg * |x - c| := by
      rw [abs_mul, abs_div, abs_of_pos hN_pos]
      have hsum_le : |∑ j : Fin (n + 1), F (pt (if x ≥ c then x else c) j) * g (pt (if x ≥ c then x else c) j)| ≤
          N * (MF * Mg) := by
        calc |∑ j : Fin (n + 1), _| ≤ ∑ j : Fin (n + 1), |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (n + 1), (MF * Mg) := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              split_ifs
              · exact mul_le_mul (hMF _ (hpt_mem x hax_le hx_mem.2 j))
                  (hMg _ (hpt_mem x hax_le hx_mem.2 j)) (abs_nonneg _) hMF_pos.le
              · exact mul_le_mul (hMF _ (hpt_mem c hac.le hcb j))
                  (hMg _ (hpt_mem c hac.le hcb j)) (abs_nonneg _) hMF_pos.le
          _ = N * (MF * Mg) := by simp [N]
      calc |x - c| / N * |∑ j : Fin (n + 1), _| ≤ |x - c| / N * (N * (MF * Mg)) := by gcongr
        _ = MF * Mg * |x - c| := by field_simp [hN_pos.ne']
    have hF_shift : ∑ j : Fin (n + 1), (F (pt U j) - F (pt L j)) ≤
        (2 * MF) * (2 * (N * |x - c| / (L - a) + 1)) := by
      have hLU : L ≤ U := min_le_max
      have hUb : U ≤ b := max_le hx_mem.2 hcb
      have h := mono_shift_sum_le n hF hMF_pos hMF (sub_pos.mp hLa_pos) hLU hUb
      simpa only [pt, N, hUL] using h
    have hterm2 : |((L - a) / N) * ∑ j : Fin (n + 1), (F (pt x j) * g (pt x j) - F (pt c j) * g (pt c j))| ≤
        (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
          Mg * (2 * MF) * (2 * |x - c| + 2 * (L - a) / N) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have hterm_pt : ∀ j : Fin (n + 1),
          |F (pt x j) * g (pt x j) - F (pt c j) * g (pt c j)| ≤
            MF * (ε / (4 * MF * (b - a + 1))) + Mg * (F (pt U j) - F (pt L j)) := by
        intro j
        have hxj := hpt_mem x hax_le hx_mem.2 j
        have hcj := hpt_mem c hac.le hcb j
        have hdist_pt : dist (pt x j) (pt c j) < δg := by
          rw [Real.dist_eq]
          have hsub : pt x j - pt c j = ((((j : ℕ) : ℝ) + 1 / 2) / N) * (x - c) := by
            dsimp only [pt]; field_simp [hN_pos.ne']; ring
          rw [hsub, abs_mul]
          have hcoef : |(((j : ℕ) : ℝ) + 1 / 2) / N| ≤ 1 := by
            have hj1 : ((j : ℕ) : ℝ) + 1 / 2 ≤ N := by
              have : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
              have : ((j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
              dsimp only [N]; linarith
            rw [abs_of_nonneg (by positivity), div_le_one hN_pos]; exact hj1
          calc |(((j : ℕ) : ℝ) + 1 / 2) / N| * |x - c| ≤ 1 * |x - c| :=
                mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
            _ = |x - c| := one_mul _
            _ < δg := hxc_δ
        have hgd : |g (pt x j) - g (pt c j)| ≤ ε / (4 * MF * (b - a + 1)) :=
          (hδg_prop _ hxj _ hcj hdist_pt).le
        have hFd : |F (pt x j) - F (pt c j)| = F (pt U j) - F (pt L j) := by
          rcases le_total x c with h | h
          · have hL : L = x := min_eq_left h
            have hU : U = c := max_eq_right h
            have hle_pt : pt x j ≤ pt c j := by
              dsimp only [pt]; gcongr
            have hFle : F (pt x j) ≤ F (pt c j) := hF hxj hcj hle_pt
            rw [hL, hU, abs_of_nonpos (sub_nonpos.mpr hFle)]; ring
          · have hL : L = c := min_eq_right h
            have hU : U = x := max_eq_left h
            have hle_pt : pt c j ≤ pt x j := by
              dsimp only [pt]; gcongr
            have hFle : F (pt c j) ≤ F (pt x j) := hF hcj hxj hle_pt
            rw [hL, hU, abs_of_nonneg (sub_nonneg.mpr hFle)]
        have hsp : F (pt x j) * g (pt x j) - F (pt c j) * g (pt c j) =
            F (pt x j) * (g (pt x j) - g (pt c j)) + (F (pt x j) - F (pt c j)) * g (pt c j) := by ring
        rw [hsp]
        calc |F (pt x j) * (g (pt x j) - g (pt c j)) + (F (pt x j) - F (pt c j)) * g (pt c j)|
            ≤ |F (pt x j) * (g (pt x j) - g (pt c j))| + |(F (pt x j) - F (pt c j)) * g (pt c j)| :=
              abs_add_le _ _
          _ = |F (pt x j)| * |g (pt x j) - g (pt c j)| + |F (pt x j) - F (pt c j)| * |g (pt c j)| := by
              rw [abs_mul, abs_mul]
          _ ≤ MF * (ε / (4 * MF * (b - a + 1))) + (F (pt U j) - F (pt L j)) * Mg := by
              have hF_nn : 0 ≤ F (pt U j) - F (pt L j) := by rw [← hFd]; exact abs_nonneg _
              rw [hFd]
              exact add_le_add (mul_le_mul (hMF _ hxj) hgd (abs_nonneg _) hMF_pos.le)
                (mul_le_mul le_rfl (hMg _ hcj) (abs_nonneg _) hF_nn)
          _ = MF * (ε / (4 * MF * (b - a + 1))) + Mg * (F (pt U j) - F (pt L j)) := by ring
      calc (L - a) / N * |∑ j : Fin (n + 1), _|
          ≤ (L - a) / N * ∑ j : Fin (n + 1), |_| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (L - a) / N * ∑ j : Fin (n + 1),
              (MF * (ε / (4 * MF * (b - a + 1))) + Mg * (F (pt U j) - F (pt L j))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm_pt j) (by positivity)
        _ = (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
              (L - a) / N * (Mg * ∑ j : Fin (n + 1), (F (pt U j) - F (pt L j))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum (f := fun j => F (pt U j) - F (pt L j))]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
            rw [mul_add]
            congr 1
            dsimp only [N]; field_simp [hN_pos.ne']
        _ ≤ (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
              (L - a) / N * (Mg * ((2 * MF) * (2 * (N * |x - c| / (L - a) + 1)))) := by
            gcongr
        _ = (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
              Mg * (2 * MF) * (2 * |x - c| + 2 * (L - a) / N) := by
            field_simp [hN_pos.ne', hLa_pos.ne']
    have htri := abs_add_le
      (((x - c) / N) * (∑ j : Fin (n + 1), F (pt (if x ≥ c then x else c) j) * g (pt (if x ≥ c then x else c) j)))
      (((L - a) / N) * (∑ j : Fin (n + 1), (F (pt x j) * g (pt x j) - F (pt c j) * g (pt c j))))
    linarith [htri, hterm1, hterm2]
  have hlim_rhs : Tendsto (fun n : ℕ =>
      MF * Mg * |x - c| + (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
        Mg * (2 * MF) * (2 * |x - c| + 2 * (L - a) / ((n : ℝ) + 1))) atTop
      (𝓝 (MF * Mg * |x - c| + (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
        Mg * (2 * MF) * (2 * |x - c| + 0))) := by
    have h0 : Tendsto (fun n : ℕ => 2 * (L - a) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (2 * (L - a))
    exact ((tendsto_const_nhds.add h0).const_mul _).const_add _
  have hle_lim : |rInt a x (fun t => F t * g t) - rInt a c (fun t => F t * g t)| ≤
      MF * Mg * |x - c| + (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) +
        Mg * (2 * MF) * (2 * |x - c| + 0) :=
    le_of_tendsto_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hIx.sub hIc)) hlim_rhs
      (Eventually.of_forall hbound)
  have hb1 : MF * Mg * |x - c| < ε / 4 := by
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * MF * Mg + 1)).mp hxc_1
    have hrew : 4 * (MF * Mg * |x - c|) + |x - c| = |x - c| * (4 * MF * Mg + 1) := by ring
    linarith [abs_nonneg (x - c), hmul, hrew]
  have hb2 : (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) < ε / 4 := by
    have hLb : L - a ≤ b - a := by linarith [min_le_right x c]
    have hsimp : (L - a) * (MF * (ε / (4 * MF * (b - a + 1)))) =
        (ε / 4) * ((L - a) / (b - a + 1)) := by
      field_simp [hMF_pos.ne', show (b - a + 1 : ℝ) ≠ 0 by linarith]
    rw [hsimp]
    have hfrac : (L - a) / (b - a + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have := mul_lt_mul_of_pos_left hfrac (show (0 : ℝ) < ε / 4 by linarith)
    linarith
  have hb3 : Mg * (2 * MF) * (2 * |x - c| + 0) < ε / 3 := by
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 12 * Mg * MF + 1)).mp hxc_2
    have hrew : 3 * (Mg * (2 * MF) * (2 * |x - c| + 0)) + |x - c| = |x - c| * (12 * Mg * MF + 1) := by ring
    linarith [abs_nonneg (x - c), hmul, hrew]
  linarith

/-- Interval additivity `rInt a c (F * g) + rInt c b (F * g) = rInt a b (F * g)` for `a ≤ c ≤ b`,
`F` monotone, `g` continuous. -/
theorem rInt_add_adjacent_of_mono_mul_continuousOn {F g : ℝ → ℝ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hF : MonotoneOn F (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) :
    rInt a c (fun t => F t * g t) + rInt c b (fun t => F t * g t) =
      rInt a b (fun t => F t * g t) := by
  rcases eq_or_lt_of_le hac with rfl | hac_lt
  · simp [rInt_self]
  rcases eq_or_lt_of_le hcb with rfl | hcb_lt
  · simp [rInt_self]
  have hab_lt : a < b := lt_trans hac_lt hcb_lt
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  have hca_pos : 0 < c - a := sub_pos.mpr hac_lt
  -- Approximate c by rational grid points c_M = a + (k_M / M) * (b - a)
  let seq : ℕ → ℝ := fun M =>
    let k := Nat.floor (((M + 2 : ℕ) : ℝ) * ((c - a) / (b - a)))
    a + (k : ℝ) / ((M + 2 : ℕ) : ℝ) * (b - a)
  have hseq_tendsto : Tendsto seq atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((b - a) / ε)
    refine ⟨M₀, fun M hM => ?_⟩
    rw [Real.dist_eq]
    set t := ((M + 2 : ℕ) : ℝ) * ((c - a) / (b - a))
    have ht0 : 0 ≤ t := by positivity
    have hfl1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
    have hfl2 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
    have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have hdiff : seq M - c = ((Nat.floor t : ℝ) - t) * ((b - a) / ((M + 2 : ℕ) : ℝ)) := by
      dsimp only [seq, t]; field_simp [hM2_pos.ne', hba_pos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hba_pos hM2_pos)]
    have habs1 : |(Nat.floor t : ℝ) - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hM2_gt : (b - a) / ((M + 2 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hM2_pos]
      have h1 : (M₀ : ℝ) < ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ < M + 2)
      have h2 : b - a < (M₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hM₀
      nlinarith
    calc |(Nat.floor t : ℝ) - t| * ((b - a) / ((M + 2 : ℕ) : ℝ))
        ≤ 1 * ((b - a) / ((M + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right habs1 (by positivity)
      _ < ε := by linarith
  have hgrid_eq : ∀ᶠ M in atTop,
      rInt a (seq M) (fun t => F t * g t) + rInt (seq M) b (fun t => F t * g t) =
        rInt a b (fun t => F t * g t) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((b - a) / (c - a))
    refine eventually_atTop.mpr ⟨M₀, fun M hM => ?_⟩
    set t := ((M + 2 : ℕ) : ℝ) * ((c - a) / (b - a))
    have ht0 : 0 ≤ t := by positivity
    have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have ht_gt1 : 1 < t := by
      have h1 : (M₀ : ℝ) < ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : M₀ < M + 2)
      have h2 : b - a < (M₀ : ℝ) * (c - a) := (div_lt_iff₀ hca_pos).mp hM₀
      dsimp only [t]; rw [mul_div_assoc', one_lt_div hba_pos]; nlinarith
    have ht_lt : t < ((M + 2 : ℕ) : ℝ) := by
      dsimp only [t]
      have : (c - a) / (b - a) < 1 := by rw [div_lt_one hba_pos]; linarith
      nlinarith
    have hk_pos : 0 < Nat.floor t := Nat.floor_pos.mpr ht_gt1.le
    have hk_lt : Nat.floor t < M + 2 := (Nat.floor_lt ht0).mpr ht_lt
    have hseq_mem : seq M ∈ Set.Icc a b := by
      have hfl1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
      have hfl0 : (0 : ℝ) ≤ (Nat.floor t : ℝ) := Nat.cast_nonneg _
      constructor
      · dsimp only [seq]; linarith [show 0 ≤ (Nat.floor t : ℝ) / ((M + 2 : ℕ) : ℝ) * (b - a) by positivity]
      · dsimp only [seq]
        have : (Nat.floor t : ℝ) / ((M + 2 : ℕ) : ℝ) * (b - a) ≤ c - a := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hM2_pos]
          have : t * (b - a) = ((M + 2 : ℕ) : ℝ) * (c - a) := by
            dsimp only [t]; field_simp [hba_pos.ne']
          nlinarith
        linarith
    exact rInt_grid_split hk_pos hk_lt
      (rIntegrable_mono_mul_continuousOn hseq_mem.1
        (hF.mono (Set.Icc_subset_Icc_right hseq_mem.2)) (hg.mono (Set.Icc_subset_Icc_right hseq_mem.2)))
      (rIntegrable_mono_mul_continuousOn hseq_mem.2
        (hF.mono (Set.Icc_subset_Icc_left hseq_mem.1)) (hg.mono (Set.Icc_subset_Icc_left hseq_mem.1)))
      (rIntegrable_mono_mul_continuousOn hab_lt.le hF hg)
  have hseq_in : ∀ᶠ M in atTop, seq M ∈ Set.Icc a b := by
    refine eventually_atTop.mpr ⟨0, fun M _ => ?_⟩
    set t := ((M + 2 : ℕ) : ℝ) * ((c - a) / (b - a))
    have ht0 : 0 ≤ t := by positivity
    have hfl1 : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
    have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    constructor
    · dsimp only [seq]; linarith [show 0 ≤ (Nat.floor t : ℝ) / ((M + 2 : ℕ) : ℝ) * (b - a) by positivity]
    · dsimp only [seq]
      have : (Nat.floor t : ℝ) / ((M + 2 : ℕ) : ℝ) * (b - a) ≤ c - a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM2_pos]
        have : t * (b - a) = ((M + 2 : ℕ) : ℝ) * (c - a) := by
          dsimp only [t]; field_simp [hba_pos.ne']
        nlinarith
      linarith
  have hlim1 : Tendsto (fun M => rInt a (seq M) (fun t => F t * g t)) atTop
      (𝓝 (rInt a c (fun t => F t * g t))) :=
    (rInt_mono_mul_cont_right hac_lt hcb hF hg).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto hseq_in)
  -- For the right piece rInt (seq M) b, reflect t ↦ -t to apply rInt_mono_mul_cont_right!
  have hlim2 : Tendsto (fun M => rInt (seq M) b (fun t => F t * g t)) atTop
      (𝓝 (rInt c b (fun t => F t * g t))) := by
    let F' : ℝ → ℝ := fun u => -F (-u)
    let g' : ℝ → ℝ := fun u => -g (-u)
    have hF' : MonotoneOn F' (Set.Icc (-b) (-a)) := by
      intro u hu v hv huv
      have h1 : -v ∈ Set.Icc a b := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have h2 : -u ∈ Set.Icc a b := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h3 := hF h1 h2 (by linarith)
      dsimp only [F']; linarith
    have hg' : ContinuousOn g' (Set.Icc (-b) (-a)) := by
      have hneg : ContinuousOn (fun u : ℝ => -u) (Set.Icc (-b) (-a)) := continuous_neg.continuousOn
      have hmaps : Set.MapsTo (fun u : ℝ => -u) (Set.Icc (-b) (-a)) (Set.Icc a b) := fun u hu =>
        ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact (hg.comp hneg hmaps).neg
    have href : ∀ x ∈ Set.Icc a b, rInt x b (fun t => F t * g t) = rInt (-b) (-x) (fun u => F' u * g' u) := by
      intro x hx
      have hfg' : (fun u => F' u * g' u) = fun u => F (-u) * g (-u) := by ext u; dsimp only [F', g']; ring
      rw [hfg']
      have hI := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hx.2
        (hF.mono (Set.Icc_subset_Icc_left hx.1)) (hg.mono (Set.Icc_subset_Icc_left hx.1)))
      have hI' := hasRInt_neg_arg (a := -b) (b := -x) (by simpa using hI)
      exact (rInt_eq_of_hasRInt hI').symm
    have ht_neg : Tendsto (fun M => -seq M) atTop (𝓝[Set.Icc (-b) (-a)] (-c)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto.neg ?_
      filter_upwards [hseq_in] with M hM
      exact ⟨by linarith [hM.2], by linarith [hM.1]⟩
    have hlim' := (rInt_mono_mul_cont_right (show -b < -c by linarith) (show -c ≤ -a by linarith) hF' hg').comp ht_neg
    rw [href c ⟨hac, hcb⟩]
    refine hlim'.congr' ?_
    filter_upwards [hseq_in] with M hM
    exact (href (seq M) hM).symm
  exact tendsto_nhds_unique (hlim1.add hlim2) (tendsto_const_nhds.congr' (by filter_upwards [hgrid_eq] with M hM; exact hM.symm))

/-- Interval additivity for continuous functions on `[a, b]`. -/
lemma rInt_add_adjacent_of_continuousOn {g : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    rInt a c g + rInt c b g = rInt a b g := by
  have h := rInt_add_adjacent_of_mono_mul_continuousOn (F := fun _ => (1 : ℝ)) (g := g) hac hcb
    (fun _ _ _ _ _ => le_rfl) hg
  simpa using h

/-- Fermat's theorem: derivative vanishes at an interior local maximum. -/
private lemma hasDerivAt_eq_zero_of_localMax {F : ℝ → ℝ} {x f' : ℝ}
    (hFd : HasDerivAt F f' x) (hmax : ∀ᶠ y in 𝓝 x, F y ≤ F x) : f' = 0 := by
  by_contra hne
  have hlim := Metric.tendsto_nhds_nhds.mp (hasDerivAt_iff_tendsto.mp hFd) (|f'| / 2) (by positivity)
  obtain ⟨δ₁, hδ₁, hprop⟩ := hlim
  obtain ⟨δ₂, hδ₂, hmax'⟩ := Metric.eventually_nhds_iff.mp hmax
  set δ := min δ₁ δ₂ / 2
  have hδ_pos : 0 < δ := by positivity
  -- Step in the direction of sign(f') so (y - x) * f' = δ * |f'| > 0, contradicting F y ≤ F x
  set y := x + (if 0 < f' then δ else -δ)
  have hy_sub : y - x = if 0 < f' then δ else -δ := by dsimp only [y]; ring
  have hy_abs : |y - x| = δ := by rw [hy_sub]; split_ifs <;> simp [abs_of_pos hδ_pos]
  have hy_dist1 : dist y x < δ₁ := by rw [Real.dist_eq, hy_abs]; dsimp only [δ]; linarith [min_le_left δ₁ δ₂]
  have hy_dist2 : dist y x < δ₂ := by rw [Real.dist_eq, hy_abs]; dsimp only [δ]; linarith [min_le_right δ₁ δ₂]
  have h1 := hprop hy_dist1
  have h2 := hmax' hy_dist2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  simp only [smul_eq_mul, Real.norm_eq_abs, hy_abs] at h1
  have hmul : (y - x) * f' = δ * |f'| := by
    rw [hy_sub]; split_ifs with hp
    · rw [abs_of_pos hp]
    · push_neg at hp
      have hneg : f' < 0 := lt_of_le_of_ne hp hne
      rw [abs_of_neg hneg]; ring
  have h3 : δ * |f'| ≤ abs (F y - F x - (y - x) * f') := by
    rw [hmul]
    have hnonpos : F y - F x - δ * |f'| ≤ -(δ * |f'|) := by linarith
    have hneg_le : -(F y - F x - δ * |f'|) ≤ abs (F y - F x - δ * |f'|) := neg_le_abs _
    linarith
  have h4 : abs (F y - F x - (y - x) * f') < δ * (|f'| / 2) := by
    have := mul_lt_mul_of_pos_left h1 hδ_pos
    field_simp [hδ_pos.ne'] at this ⊢; linarith
  have hpos_f : 0 < |f'| := abs_pos.mpr hne
  nlinarith

lemma hasDerivAt_neg_real {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => -f t) (-f') x := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  refine hf.congr fun y => ?_
  simp only [smul_eq_mul, Real.norm_eq_abs]
  congr 1
  rw [show -f y - -f x - (y - x) * -f' = -(f y - f x - (y - x) * f') by ring, abs_neg]

lemma hasDerivAt_const_mul_real (c : ℝ) {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => c * f t) (c * f') x := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  have h1 : Tendsto (fun y => |c| * (‖y - x‖⁻¹ * ‖f y - f x - (y - x) • f'‖)) (𝓝 x) (𝓝 (|c| * 0)) :=
    tendsto_const_nhds.mul hf
  rw [mul_zero] at h1
  refine h1.congr fun y => ?_
  simp only [smul_eq_mul, Real.norm_eq_abs]
  rw [show c * f y - c * f x - (y - x) * (c * f') = c * (f y - f x - (y - x) * f') by ring, abs_mul]
  ring

lemma hasDerivAt_add_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t + g t) (f' + g') x := by
  rw [hasDerivAt_iff_tendsto] at hf hg ⊢
  refine squeeze_zero (fun y => by positivity) (fun y => ?_) (by simpa using hf.add hg)
  simp only [smul_eq_mul, Real.norm_eq_abs]
  rw [show f y + g y - (f x + g x) - (y - x) * (f' + g') =
      (f y - f x - (y - x) * f') + (g y - g x - (y - x) * g') by ring]
  have htri := abs_add_le (f y - f x - (y - x) * f') (g y - g x - (y - x) * g')
  calc |y - x|⁻¹ * |(f y - f x - (y - x) * f') + (g y - g x - (y - x) * g')|
      ≤ |y - x|⁻¹ * (|f y - f x - (y - x) * f'| + |g y - g x - (y - x) * g'|) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = |y - x|⁻¹ * |f y - f x - (y - x) * f'| + |y - x|⁻¹ * |g y - g x - (y - x) * g'| :=
        mul_add _ _ _

lemma hasDerivAt_sub_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t - g t) (f' - g') x := by
  simpa [sub_eq_add_neg] using hasDerivAt_add_real hf (hasDerivAt_neg_real hg)

lemma hasDerivAt_mul_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  have hgc : ContinuousAt g x := hg.continuousAt
  rw [hasDerivAt_iff_tendsto] at hf hg ⊢
  have hterm1 : Tendsto (fun y => |g y| * (‖y - x‖⁻¹ * ‖f y - f x - (y - x) • f'‖)) (𝓝 x) (𝓝 (|g x| * 0)) :=
    (continuous_abs.continuousAt.comp hgc).tendsto.mul hf
  have hterm2 : Tendsto (fun y => |f x| * (‖y - x‖⁻¹ * ‖g y - g x - (y - x) • g'‖)) (𝓝 x) (𝓝 (|f x| * 0)) :=
    tendsto_const_nhds.mul hg
  have hterm3 : Tendsto (fun y => |f'| * |g y - g x|) (𝓝 x) (𝓝 (|f'| * 0)) := by
    refine tendsto_const_nhds.mul ?_
    have hsub : Tendsto (fun y => g y - g x) (𝓝 x) (𝓝 (g x - g x)) := hgc.tendsto.sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa using (continuous_abs.tendsto 0).comp hsub
  have hsum : Tendsto (fun y =>
      |g y| * (‖y - x‖⁻¹ * ‖f y - f x - (y - x) • f'‖) +
      |f x| * (‖y - x‖⁻¹ * ‖g y - g x - (y - x) • g'‖) +
      |f'| * |g y - g x|) (𝓝 x) (𝓝 0) := by
    simpa using (hterm1.add hterm2).add hterm3
  refine squeeze_zero (fun y => by positivity) (fun y => ?_) hsum
  simp only [smul_eq_mul, Real.norm_eq_abs]
  have hid : f y * g y - f x * g x - (y - x) * (f' * g x + f x * g') =
      g y * (f y - f x - (y - x) * f') + f x * (g y - g x - (y - x) * g') +
      (y - x) * f' * (g y - g x) := by ring
  rw [hid]
  have htri : |g y * (f y - f x - (y - x) * f') + f x * (g y - g x - (y - x) * g') +
      (y - x) * f' * (g y - g x)| ≤
      |g y| * |f y - f x - (y - x) * f'| + |f x| * |g y - g x - (y - x) * g'| +
      |y - x| * (|f'| * |g y - g x|) := by
    have h1 := abs_add_le (g y * (f y - f x - (y - x) * f') + f x * (g y - g x - (y - x) * g'))
      ((y - x) * f' * (g y - g x))
    have h2 := abs_add_le (g y * (f y - f x - (y - x) * f')) (f x * (g y - g x - (y - x) * g'))
    simp only [abs_mul] at h1 h2 ⊢; linarith
  have hinv_le : |y - x|⁻¹ * |y - x| ≤ 1 := by
    by_cases hyx : y = x
    · subst hyx; simp
    · rw [inv_mul_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr hyx))]
  calc |y - x|⁻¹ * |g y * (f y - f x - (y - x) * f') + f x * (g y - g x - (y - x) * g') +
          (y - x) * f' * (g y - g x)|
      ≤ |y - x|⁻¹ * (|g y| * |f y - f x - (y - x) * f'| + |f x| * |g y - g x - (y - x) * g'| +
          |y - x| * (|f'| * |g y - g x|)) := mul_le_mul_of_nonneg_left htri (by positivity)
    _ = |g y| * (|y - x|⁻¹ * |f y - f x - (y - x) * f'|) +
        |f x| * (|y - x|⁻¹ * |g y - g x - (y - x) * g'|) +
        (|y - x|⁻¹ * |y - x|) * (|f'| * |g y - g x|) := by ring
    _ ≤ |g y| * (|y - x|⁻¹ * |f y - f x - (y - x) * f'|) +
        |f x| * (|y - x|⁻¹ * |g y - g x - (y - x) * g'|) +
        1 * (|f'| * |g y - g x|) := by gcongr
    _ = _ := by ring

/-- Rolle's theorem on `[a, b]` using compactness of `[a, b]`. -/
lemma exists_deriv_zero_of_eq_Icc {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hFc : ContinuousOn F (Set.Icc a b)) (hFd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x)
    (heq : F a = F b) : ∃ ξ ∈ Set.Ioo a b, f ξ = 0 := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab.le⟩
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne hFc
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne hFc
  by_cases h1 : xmax ∈ Set.Ioo a b
  · refine ⟨xmax, h1, hasDerivAt_eq_zero_of_localMax (hFd xmax h1) ?_⟩
    exact Filter.Eventually.mono (Ioo_mem_nhds h1.1 h1.2) fun y hy => hxmax (Set.Ioo_subset_Icc_self hy)
  · by_cases h2 : xmin ∈ Set.Ioo a b
    · refine ⟨xmin, h2, ?_⟩
      have hneg_d : HasDerivAt (fun t => -F t) (-f xmin) xmin := hasDerivAt_neg_real (hFd xmin h2)
      have h0 := hasDerivAt_eq_zero_of_localMax hneg_d
        (Filter.Eventually.mono (Ioo_mem_nhds h2.1 h2.2) fun y hy => neg_le_neg (hxmin (Set.Ioo_subset_Icc_self hy)))
      linarith
    · have hFmax : F xmax = F a := by
        rcases eq_or_lt_of_le hxmax_mem.1 with rfl | hlt1
        · rfl
        · rcases eq_or_lt_of_le hxmax_mem.2 with rfl | hlt2
          · exact heq.symm
          · exact absurd ⟨hlt1, hlt2⟩ h1
      have hFmin : F xmin = F a := by
        rcases eq_or_lt_of_le hxmin_mem.1 with rfl | hlt1
        · rfl
        · rcases eq_or_lt_of_le hxmin_mem.2 with rfl | hlt2
          · exact heq.symm
          · exact absurd ⟨hlt1, hlt2⟩ h2
      set mid := (a + b) / 2
      have hmid : mid ∈ Set.Ioo a b := ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
      refine ⟨mid, hmid, hasDerivAt_eq_zero_of_localMax (hFd mid hmid) ?_⟩
      have hconst : ∀ y ∈ Set.Ioo a b, F y = F a := fun y hy =>
        le_antisymm ((hxmax (Set.Ioo_subset_Icc_self hy)).trans_eq hFmax)
          (hFmin.symm.trans_le (hxmin (Set.Ioo_subset_Icc_self hy)))
      exact Filter.Eventually.mono (Ioo_mem_nhds hmid.1 hmid.2) fun y hy => by
        rw [hconst y hy, hconst mid hmid]

/-- Mean Value Theorem on `[a, b]`. -/
lemma exists_hasDerivAt_eq_slope_Icc {F f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hFc : ContinuousOn F (Set.Icc a b)) (hFd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x) :
    ∃ ξ ∈ Set.Ioo a b, F b - F a = f ξ * (b - a) := by
  let G : ℝ → ℝ := fun x => (b - a) * F x - (F b - F a) * x
  let g : ℝ → ℝ := fun x => (b - a) * f x - (F b - F a)
  have hGc : ContinuousOn G (Set.Icc a b) :=
    (continuousOn_const.mul hFc).sub (continuousOn_const.mul continuousOn_id)
  have hGd : ∀ x ∈ Set.Ioo a b, HasDerivAt G (g x) x := fun x hx => by
    have h1 : HasDerivAt (fun t : ℝ => (b - a) * F t) ((b - a) * f x) x :=
      hasDerivAt_const_mul_real (b - a) (hFd x hx)
    have h2 : HasDerivAt (fun t : ℝ => (F b - F a) * t) (F b - F a) x := by
      simpa [mul_one] using hasDerivAt_const_mul_real (F b - F a) (hasDerivAt_id x)
    exact hasDerivAt_sub_real h1 h2
  have hGeq : G a = G b := by dsimp only [G]; ring
  obtain ⟨ξ, hξ, hξ0⟩ := exists_deriv_zero_of_eq_Icc hab hGc hGd hGeq
  refine ⟨ξ, hξ, ?_⟩
  dsimp only [g] at hξ0; linarith

/-- Fundamental Theorem of Calculus for uniform midpoint Riemann sums. -/
theorem hasRInt_of_hasDerivAt {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hFc : ContinuousOn F (Set.Icc a b))
    (hFd : ∀ x ∈ Set.Ioo a b, HasDerivAt F (f x) x) :
    HasRInt f a b (F b - F a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simpa using hasRInt_self f a
  have hba : 0 < b - a := sub_pos.mpr hlt
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [HasRInt, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N₀, fun n hn => ?_⟩
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  have hh_lt : (b - a) / N < δ := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (N₀ : ℝ) < N := by dsimp only [N]; have : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    have h2 : b - a < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₀
    nlinarith
  let t : ℕ → ℝ := fun k => a + (k : ℝ) * (b - a) / N
  have ht_mem : ∀ k ≤ n + 1, t k ∈ Set.Icc a b := fun k hk => by
    constructor
    · dsimp only [t]; linarith [show 0 ≤ (k : ℝ) * (b - a) / N by positivity]
    · dsimp only [t]
      have hk' : (k : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hk
      have : (k : ℝ) * (b - a) / N ≤ b - a := by rw [div_le_iff₀ hN_pos]; nlinarith
      linarith
  have hmvt : ∀ k : Fin (n + 1), ∃ ξ ∈ Set.Ioo (t k.1) (t (k.1 + 1)),
      F (t (k.1 + 1)) - F (t k.1) = f ξ * ((b - a) / N) := by
    intro k
    have htk_lt : t k.1 < t (k.1 + 1) := by
      dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]
      have : (b - a) / N > 0 := by positivity
      have hdiff : a + ((k : ℕ) + 1 : ℝ) * (b - a) / N - (a + (k : ℕ) * (b - a) / N) = (b - a) / N := by
        field_simp [hN_pos.ne']; ring
      linarith
    have hsub : Set.Icc (t k.1) (t (k.1 + 1)) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (ht_mem k.1 k.isLt.le).1 (ht_mem (k.1 + 1) k.isLt).2
    have hsub_o : Set.Ioo (t k.1) (t (k.1 + 1)) ⊆ Set.Ioo a b := fun x hx =>
      ⟨(ht_mem k.1 k.isLt.le).1.trans_lt hx.1, hx.2.trans_le (ht_mem (k.1 + 1) k.isLt).2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope_Icc htk_lt (hFc.mono hsub)
      (fun x hx => hFd x (hsub_o hx))
    refine ⟨ξ, hξ, ?_⟩
    have hlen : t (k.1 + 1) - t k.1 = (b - a) / N := by
      dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]; field_simp [hN_pos.ne']; ring
    rwa [hlen] at hslope
  choose ξ hξ_mem hξ_eq using hmvt
  have htele : F b - F a = ∑ k : Fin (n + 1), (F (t (k.1 + 1)) - F (t k.1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => F (t (k + 1)) - F (t k)) (n + 1),
      Finset.sum_range_sub (fun k => F (t k)) (n + 1)]
    have ht0 : t 0 = a := by simp [t]
    have htn : t (n + 1) = b := by
      dsimp only [t, N]; rw [Nat.cast_add, Nat.cast_one]; field_simp [hN_pos.ne']; ring
    rw [ht0, htn]
  rw [Real.dist_eq]
  have hdiff_sum : riemannSum f a b n - (F b - F a) =
      ((b - a) / N) * ∑ k : Fin (n + 1),
        (f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / N) - f (ξ k)) := by
    rw [htele]
    unfold riemannSum
    simp_rw [hξ_eq, ← Finset.sum_mul, Finset.sum_sub_distrib]
    dsimp only [N]; ring
  rw [hdiff_sum, abs_mul, abs_of_pos (by positivity)]
  have hterm_le : ∀ k : Fin (n + 1),
      |f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / N) - f (ξ k)| ≤ ε / (2 * (b - a)) := by
    intro k
    set m := a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / N
    have hm_sub : t k.1 ≤ m ∧ m ≤ t (k.1 + 1) := by
      dsimp only [t, m]; rw [Nat.cast_add, Nat.cast_one]
      constructor <;> rw [add_le_add_iff_left, div_le_div_iff_of_pos_right hN_pos] <;> nlinarith
    have hm_mem : m ∈ Set.Icc a b := midpoint_mem_Icc hab n k
    have hξ_ab : ξ k ∈ Set.Icc a b :=
      ⟨(ht_mem k.1 k.isLt.le).1.trans (hξ_mem k).1.le, (hξ_mem k).2.le.trans (ht_mem (k.1 + 1) k.isLt).2⟩
    have hdist : dist m (ξ k) < δ := by
      rw [Real.dist_eq]
      have hlen : t (k.1 + 1) - t k.1 = (b - a) / N := by
        dsimp only [t]; rw [Nat.cast_add, Nat.cast_one]; field_simp [hN_pos.ne']; ring
      have habs : |m - ξ k| ≤ (b - a) / N := by
        rw [abs_le]; constructor <;> linarith [(hξ_mem k).1, (hξ_mem k).2]
      exact habs.trans_lt hh_lt
    exact (hδ_prop m hm_mem (ξ k) hξ_ab hdist).le
  calc (b - a) / N * |∑ k : Fin (n + 1), _|
      ≤ (b - a) / N * ∑ k : Fin (n + 1), |_| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (b - a) / N * ∑ _k : Fin (n + 1), (ε / (2 * (b - a))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm_le k) (by positivity)
    _ = ε / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        dsimp only [N]; field_simp [hN_pos.ne', hba.ne']
    _ < ε := by linarith

/-- Continuity of parameter-dependent integral `x ↦ rInt c d (fun y => H (x, y))` for continuous `H`. -/
lemma continuousOn_rInt_param {H : ℝ × ℝ → ℝ} {a b c d : ℝ} (_hab : a ≤ b) (hcd : c ≤ d)
    (hH : ContinuousOn H (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x => rInt c d (fun y => H (x, y))) (Set.Icc a b) := by
  have hdc1 : 0 < d - c + 1 := by linarith
  have huc : UniformContinuousOn H (Set.Icc a b ×ˢ Set.Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (2 * (d - c + 1))) (by positivity)
  refine ⟨δ, hδ, fun x' hx' hdist => ?_⟩
  rw [Real.dist_eq]
  have h1 : HasRInt (fun y => H (x', y)) c d (rInt c d (fun y => H (x', y))) :=
    hasRInt_rInt (rIntegrable_of_continuousOn hcd
      (hH.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx', hy⟩))
  have h2 : HasRInt (fun y => H (x, y)) c d (rInt c d (fun y => H (x, y))) :=
    hasRInt_rInt (rIntegrable_of_continuousOn hcd
      (hH.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩))
  have hbd : ∀ y ∈ Set.Icc c d, |H (x', y) - H (x, y)| ≤ ε / (2 * (d - c + 1)) := fun y hy => by
    have hpd : dist (x', y) (x, y) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
    exact (hδ_prop (x', y) ⟨hx', hy⟩ (x, y) ⟨hx, hy⟩ hpd).le
  have hle := abs_hasRInt_le_const hcd (hasRInt_sub h1 h2) hbd
  have hlt : (ε / (2 * (d - c + 1))) * (d - c) < ε := by
    have hdc : 0 ≤ d - c := sub_nonneg.mpr hcd
    have hdc1 : (0 : ℝ) < d - c + 1 := by linarith
    have : (ε / (2 * (d - c + 1))) * (d - c) = (ε / 2) * ((d - c) / (d - c + 1)) := by
      field_simp [hdc1.ne']
    rw [this]
    have hfrac : (d - c) / (d - c + 1) < 1 := by rw [div_lt_one hdc1]; linarith
    nlinarith
  exact hle.trans_lt hlt

/-- 2D Fubini theorem on a compact rectangle `[a, b] × [c, d]` for continuous functions. -/
theorem rInt_swap_of_continuousOn {H : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hH : ContinuousOn H (Set.Icc a b ×ˢ Set.Icc c d)) :
    rInt a b (fun x => rInt c d (fun y => H (x, y))) =
      rInt c d (fun y => rInt a b (fun x => H (x, y))) := by
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hdc_nn : 0 ≤ d - c := sub_nonneg.mpr hcd
  have hba1 : 0 < b - a + 1 := by linarith
  have hdc1 : 0 < d - c + 1 := by linarith
  -- Helper: double midpoint Riemann sum converges to outer(inner) for any continuous G on [u,v]×[s,t]
  have hdouble : ∀ {u v s t : ℝ} (huv : u ≤ v) (hst : s ≤ t) {G : ℝ × ℝ → ℝ}
      (hG : ContinuousOn G (Set.Icc u v ×ˢ Set.Icc s t)),
      Tendsto (fun n : ℕ =>
        ((v - u) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
          ((t - s) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1),
            G (u + (((i : ℕ) : ℝ) + 1 / 2) * (v - u) / ((n : ℝ) + 1),
               s + (((j : ℕ) : ℝ) + 1 / 2) * (t - s) / ((n : ℝ) + 1)))
        atTop (𝓝 (rInt u v (fun x => rInt s t (fun y => G (x, y))))) := by
    intro u v s t huv hst G hG
    have hvu_nn : 0 ≤ v - u := sub_nonneg.mpr huv
    have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hst
    have hvu1 : 0 < v - u + 1 := by linarith
    have hts1 : 0 < t - s + 1 := by linarith
    have huc : UniformContinuousOn G (Set.Icc u v ×ˢ Set.Icc s t) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG
    rw [Metric.uniformContinuousOn_iff] at huc
    have houter : HasRInt (fun x => rInt s t (fun y => G (x, y))) u v
        (rInt u v (fun x => rInt s t (fun y => G (x, y)))) :=
      hasRInt_rInt (rIntegrable_of_continuousOn huv (continuousOn_rInt_param huv hst hG))
    have hdiff_zero : Tendsto (fun n : ℕ =>
        (((v - u) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
          ((t - s) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1),
            G (u + (((i : ℕ) : ℝ) + 1 / 2) * (v - u) / ((n : ℝ) + 1),
               s + (((j : ℕ) : ℝ) + 1 / 2) * (t - s) / ((n : ℝ) + 1))) -
          riemannSum (fun x => rInt s t (fun y => G (x, y))) u v n) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (2 * (v - u + 1) * (t - s + 1))) (by positivity)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t - s) / δ)
      refine ⟨N₀, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hinner_bd : ∀ x ∈ Set.Icc u v,
          |riemannSum (fun y => G (x, y)) s t n - rInt s t (fun y => G (x, y))| ≤
            (t - s) * (ε / (2 * (v - u + 1) * (t - s + 1))) := by
        intro x hx
        have hIx : HasRInt (fun y => G (x, y)) s t (rInt s t (fun y => G (x, y))) :=
          hasRInt_rInt (rIntegrable_of_continuousOn hst
            (hG.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩))
        have hstep : ∀ q : ℕ, 0 < q →
            |riemannSum (fun y => G (x, y)) s t n - riemannSum (fun y => G (x, y)) s t ((n + 1) * q - 1)| ≤
              (t - s) * (ε / (2 * (v - u + 1) * (t - s + 1))) := by
          intro q hq
          have hn1 : 0 < n + 1 := Nat.succ_pos n
          have hp_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr hn1
          have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
          have hsub := riemannSum_mul_subdiv (fun y => G (x, y)) s t hn1 hq
          rw [show n + 1 - 1 = n by omega] at hsub
          rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
          have hlen_lt : (t - s) / ((n + 1 : ℕ) : ℝ) < δ := by
            rw [div_lt_iff₀ hp_pos]
            have h1 : (N₀ : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ < n + 1)
            have h2 : t - s < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₀
            nlinarith
          have hpt : ∀ (i : Fin (n + 1)) (j : Fin q),
              |G (x, s + (((i : ℕ) : ℝ) + 1 / 2) * (t - s) / ((n + 1 : ℕ) : ℝ)) -
               G (x, s + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (t - s) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)))| ≤
                ε / (2 * (v - u + 1) * (t - s + 1)) := by
            intro i j
            set y₁ := s + (((i : ℕ) : ℝ) + 1 / 2) * (t - s) / ((n + 1 : ℕ) : ℝ)
            set y₂ := s + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (t - s) / (((n + 1 : ℕ) : ℝ) * (q : ℝ))
            have hy₁ : y₁ ∈ Set.Icc s t := by
              simpa [y₁, Nat.cast_add, Nat.cast_one] using midpoint_mem_Icc hst n i
            have hy₂ : y₂ ∈ Set.Icc s t := by
              have hlt_pq : i.1 * q + j.1 < (n + 1) * q := by
                have hi : i.1 + 1 ≤ n + 1 := i.2; have hj : j.1 < q := j.2; nlinarith
              have h1 := midpoint_mem_Icc hst ((n + 1) * q - 1) ⟨i.1 * q + j.1, by omega⟩
              have hc' : (((n + 1) * q - 1 : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) * (q : ℝ) := by
                rw [Nat.cast_sub (Nat.mul_pos hn1 hq), Nat.cast_one, Nat.cast_mul]; ring
              simpa [y₂, hc'] using h1
            have hdist_y : dist y₁ y₂ < δ := by
              rw [Real.dist_eq]
              have hdiff : y₁ - y₂ = (((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)) * ((t - s) / ((n + 1 : ℕ) : ℝ)) := by
                dsimp only [y₁, y₂]
                have hcast : (((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) = ((i : ℕ) : ℝ) * (q : ℝ) + ((j : ℕ) : ℝ) := by
                  push_cast; rfl
                rw [hcast]
                field_simp [hp_pos.ne', hq_pos.ne']; ring
              rw [hdiff, abs_mul, abs_of_nonneg (div_nonneg hts_nn hp_pos.le)]
              have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
              have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
              have hcoef : |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| ≤ 1 := by
                rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos, abs_le]; constructor <;> linarith
              calc |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| * ((t - s) / ((n + 1 : ℕ) : ℝ))
                  ≤ 1 * ((t - s) / ((n + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hcoef (by positivity)
                _ < δ := by linarith
            have hpd : dist (x, y₁) (x, y₂) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdist_y
            exact (hδ_prop (x, y₁) ⟨hx, hy₁⟩ (x, y₂) ⟨hx, hy₂⟩ hpd).le
          calc (t - s) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)) * |∑ i : Fin (n + 1), ∑ j : Fin q, _|
              ≤ (t - s) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)) * ∑ _i : Fin (n + 1), ∑ _j : Fin q,
                  (ε / (2 * (v - u + 1) * (t - s + 1))) := by
                refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun j _ => hpt i j))) (by positivity)
            _ = (t - s) * (ε / (2 * (v - u + 1) * (t - s + 1))) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hp_pos.ne', hq_pos.ne']
        have hlim_q : Tendsto (fun q : ℕ =>
            |riemannSum (fun y => G (x, y)) s t n - riemannSum (fun y => G (x, y)) s t ((n + 1) * (q + 1) - 1)|)
            atTop (𝓝 |riemannSum (fun y => G (x, y)) s t n - rInt s t (fun y => G (x, y))|) := by
          have htq : Tendsto (fun q : ℕ => riemannSum (fun y => G (x, y)) s t ((n + 1) * (q + 1) - 1))
              atTop (𝓝 (rInt s t (fun y => G (x, y)))) :=
            hIx.comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun q hq => by
              have : (n + 1) * (q + 1) ≥ q + 1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos n); omega⟩)
          exact continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub htq)
        exact le_of_tendsto hlim_q (Eventually.of_forall fun q => hstep (q + 1) (Nat.succ_pos q))
      have hsub_eq :
          (((v - u) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
            ((t - s) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1),
              G (u + (((i : ℕ) : ℝ) + 1 / 2) * (v - u) / ((n : ℝ) + 1),
                 s + (((j : ℕ) : ℝ) + 1 / 2) * (t - s) / ((n : ℝ) + 1))) -
            riemannSum (fun x => rInt s t (fun y => G (x, y))) u v n =
          ((v - u) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
            (riemannSum (fun y => G (u + (((i : ℕ) : ℝ) + 1 / 2) * (v - u) / ((n : ℝ) + 1), y)) s t n -
              rInt s t (fun y => G (u + (((i : ℕ) : ℝ) + 1 / 2) * (v - u) / ((n : ℝ) + 1), y))) := by
        unfold riemannSum; rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hsub_eq, abs_mul, abs_of_nonneg (by positivity)]
      calc (v - u) / ((n : ℝ) + 1) * |∑ i : Fin (n + 1), _|
          ≤ (v - u) / ((n : ℝ) + 1) * ∑ _i : Fin (n + 1),
              ((t - s) * (ε / (2 * (v - u + 1) * (t - s + 1)))) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => hinner_bd _ (midpoint_mem_Icc huv n i))) (by positivity)
        _ = (ε / 2) * ((v - u) / (v - u + 1)) * ((t - s) / (t - s + 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
            have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hn_ne, hvu1.ne', hts1.ne']
        _ < ε := by
            have h1 : (v - u) / (v - u + 1) ≤ 1 := (div_le_one hvu1).mpr (by linarith)
            have h2 : (t - s) / (t - s + 1) ≤ 1 := (div_le_one hts1).mpr (by linarith)
            have h1nn : 0 ≤ (v - u) / (v - u + 1) := by positivity
            have h2nn : 0 ≤ (t - s) / (t - s + 1) := by positivity
            have hprod : ((v - u) / (v - u + 1)) * ((t - s) / (t - s + 1)) ≤ 1 := by nlinarith
            nlinarith
    have hsum := hdiff_zero.add houter
    simpa using hsum
  have hS_lhs := hdouble hab hcd hH
  let H' : ℝ × ℝ → ℝ := fun p => H (p.2, p.1)
  have hH' : ContinuousOn H' (Set.Icc c d ×ˢ Set.Icc a b) :=
    hH.comp continuous_swap.continuousOn fun p hp => ⟨hp.2, hp.1⟩
  have hS_rhs := hdouble hcd hab hH'
  have hS_eq : (fun n : ℕ =>
        ((b - a) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
          ((d - c) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1),
            H (a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1),
               c + (((j : ℕ) : ℝ) + 1 / 2) * (d - c) / ((n : ℝ) + 1))) =
      fun n : ℕ =>
        ((d - c) / ((n : ℝ) + 1)) * ∑ j : Fin (n + 1),
          ((b - a) / ((n : ℝ) + 1)) * ∑ i : Fin (n + 1),
            H' (c + (((j : ℕ) : ℝ) + 1 / 2) * (d - c) / ((n : ℝ) + 1),
                a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)) := by
    ext n; dsimp only [H']
    simp_rw [← Finset.mul_sum]
    rw [← mul_assoc, ← mul_assoc, mul_comm ((b - a) / ((n : ℝ) + 1)), Finset.sum_comm]
  rw [hS_eq] at hS_lhs
  exact tendsto_nhds_unique hS_lhs hS_rhs

/-! ### Complex 1D Riemann Integral and C¹ Cauchy Rectangle Theorem -/

noncomputable def cRInt (a b : ℝ) (f : ℝ → Cx) : Cx :=
  ⟨rInt a b (fun x => (f x).re), rInt a b (fun x => (f x).im)⟩

lemma cRInt_add {a b : ℝ} {f g : ℝ → Cx}
    (hf1 : RIntegrable (fun x => (f x).re) a b) (hf2 : RIntegrable (fun x => (f x).im) a b)
    (hg1 : RIntegrable (fun x => (g x).re) a b) (hg2 : RIntegrable (fun x => (g x).im) a b) :
    cRInt a b (fun x => f x + g x) = cRInt a b f + cRInt a b g := by
  ext
  · exact rInt_eq_of_hasRInt (hasRInt_add (hasRInt_rInt hf1) (hasRInt_rInt hg1))
  · exact rInt_eq_of_hasRInt (hasRInt_add (hasRInt_rInt hf2) (hasRInt_rInt hg2))

lemma cRInt_sub {a b : ℝ} {f g : ℝ → Cx}
    (hf1 : RIntegrable (fun x => (f x).re) a b) (hf2 : RIntegrable (fun x => (f x).im) a b)
    (hg1 : RIntegrable (fun x => (g x).re) a b) (hg2 : RIntegrable (fun x => (g x).im) a b) :
    cRInt a b (fun x => f x - g x) = cRInt a b f - cRInt a b g := by
  ext
  · exact rInt_eq_of_hasRInt (hasRInt_sub (hasRInt_rInt hf1) (hasRInt_rInt hg1))
  · exact rInt_eq_of_hasRInt (hasRInt_sub (hasRInt_rInt hf2) (hasRInt_rInt hg2))

lemma cRInt_const_mul {a b : ℝ} (c : Cx) {f : ℝ → Cx}
    (hf1 : RIntegrable (fun x => (f x).re) a b) (hf2 : RIntegrable (fun x => (f x).im) a b) :
    cRInt a b (fun x => c * f x) = c * cRInt a b f := by
  ext
  · simp only [cRInt, Cx.mul_re]
    exact rInt_eq_of_hasRInt (hasRInt_sub (hasRInt_const_mul c.re (hasRInt_rInt hf1))
      (hasRInt_const_mul c.im (hasRInt_rInt hf2)))
  · simp only [cRInt, Cx.mul_im]
    exact rInt_eq_of_hasRInt (hasRInt_add (hasRInt_const_mul c.re (hasRInt_rInt hf2))
      (hasRInt_const_mul c.im (hasRInt_rInt hf1)))

lemma abs_cRInt_le_const {a b M : ℝ} {f : ℝ → Cx} (hab : a ≤ b)
    (hf1 : RIntegrable (fun x => (f x).re) a b) (hf2 : RIntegrable (fun x => (f x).im) a b)
    (hM : ∀ x ∈ Set.Icc a b, (f x).abs ≤ M) : (cRInt a b f).abs ≤ M * (b - a) := by
  -- Use complex midpoint sum bound directly!
  have hMnn : 0 ≤ M := by
    have h0 := hM a ⟨le_rfl, hab⟩
    exact (Cx.abs_nonneg _).trans h0
  have h1 : Tendsto (fun n => (⟨riemannSum (fun x => (f x).re) a b n,
      riemannSum (fun x => (f x).im) a b n⟩ : Cx).abs) atTop (𝓝 (cRInt a b f).abs) := by
    unfold Cx.abs Cx.normSq cRInt
    have t1 := hasRInt_rInt hf1
    have t2 := hasRInt_rInt hf2
    exact Real.continuous_sqrt.continuousAt.tendsto.comp ((t1.pow 2).add (t2.pow 2))
  refine le_of_tendsto h1 (Eventually.of_forall fun n => ?_)
  set zsum : Cx := ∑ k : Fin (n + 1), f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1))
  have hzeq : (⟨riemannSum (fun x => (f x).re) a b n, riemannSum (fun x => (f x).im) a b n⟩ : Cx) =
      Cx.ofReal ((b - a) / ((n : ℝ) + 1)) * zsum := by
    ext
    · simp only [riemannSum, zsum, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul, sub_zero, Cx.sum_re]
    · simp only [riemannSum, zsum, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, zero_mul, add_zero, Cx.sum_im]
  rw [hzeq, Cx.abs_mul, Cx.abs_ofReal, abs_of_nonneg (by positivity [sub_nonneg.mpr hab])]
  calc (b - a) / ((n : ℝ) + 1) * zsum.abs
      ≤ (b - a) / ((n : ℝ) + 1) * ∑ k : Fin (n + 1),
          (f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1))).abs :=
        mul_le_mul_of_nonneg_left (Cx.abs_sum_le _ _) (by positivity [sub_nonneg.mpr hab])
    _ ≤ (b - a) / ((n : ℝ) + 1) * ∑ _k : Fin (n + 1), M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hM _ (midpoint_mem_Icc hab n k))
          (by positivity [sub_nonneg.mpr hab])
    _ = M * (b - a) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn_ne]

/-- Complex differentiability predicate for `H : Cx → Cx` at `z` with derivative `d`. -/
def HasCxDerivAt (H : Cx → Cx) (d z : Cx) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ w : Cx, (w - z).abs < δ →
    (H w - H z - d * (w - z)).abs ≤ ε * (w - z).abs

lemma hasCxDerivAt_to_partial_x {H : Cx → Cx} {d : Cx} {x y : ℝ}
    (h : HasCxDerivAt H d ⟨x, y⟩) :
    HasDerivAt (fun t => (H ⟨t, y⟩).re) d.re x ∧ HasDerivAt (fun t => (H ⟨t, y⟩).im) d.im x := by
  have hre : HasDerivAt (fun t => (H ⟨t, y⟩).re) d.re x := by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hprop⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht ⊢; rw [sub_zero]
    by_cases htx : t = x
    · subst htx; simpa using hε
    have hdx : (⟨t, y⟩ - ⟨x, y⟩ : Cx).abs = |t - x| := by
      have : (⟨t, y⟩ - ⟨x, y⟩ : Cx) = Cx.ofReal (t - x) := by ext <;> simp
      rw [this, Cx.abs_ofReal]
    have hbd := hprop ⟨t, y⟩ (by rwa [hdx])
    have hsub : (H ⟨t, y⟩ - H ⟨x, y⟩ - d * (⟨t, y⟩ - ⟨x, y⟩)).re =
        (H ⟨t, y⟩).re - (H ⟨x, y⟩).re - (t - x) * d.re := by
      simp only [Cx.sub_re, Cx.mul_re, Cx.sub_im, sub_self, mul_zero, sub_zero]; ring
    have hle : |(H ⟨t, y⟩).re - (H ⟨x, y⟩).re - (t - x) * d.re| ≤ (ε / 2) * |t - x| := by
      rw [← hsub]; exact (Cx.abs_re_le _).trans (by rwa [hdx] at hbd)
    rw [abs_of_nonneg (by positivity)]
    simp only [smul_eq_mul, Real.norm_eq_abs]
    have hne : |t - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr htx)
    calc |t - x|⁻¹ * |(H ⟨t, y⟩).re - (H ⟨x, y⟩).re - (t - x) * d.re|
        ≤ |t - x|⁻¹ * ((ε / 2) * |t - x|) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp [hne]
      _ < ε := by linarith
  have him : HasDerivAt (fun t => (H ⟨t, y⟩).im) d.im x := by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hprop⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun t ht => ?_⟩
    rw [Real.dist_eq] at ht ⊢; rw [sub_zero]
    by_cases htx : t = x
    · subst htx; simpa using hε
    have hdx : (⟨t, y⟩ - ⟨x, y⟩ : Cx).abs = |t - x| := by
      have : (⟨t, y⟩ - ⟨x, y⟩ : Cx) = Cx.ofReal (t - x) := by ext <;> simp
      rw [this, Cx.abs_ofReal]
    have hbd := hprop ⟨t, y⟩ (by rwa [hdx])
    have hsub : (H ⟨t, y⟩ - H ⟨x, y⟩ - d * (⟨t, y⟩ - ⟨x, y⟩)).im =
        (H ⟨t, y⟩).im - (H ⟨x, y⟩).im - (t - x) * d.im := by
      simp only [Cx.sub_im, Cx.mul_im, Cx.sub_re, sub_self, mul_zero, zero_add]; ring
    have hle : |(H ⟨t, y⟩).im - (H ⟨x, y⟩).im - (t - x) * d.im| ≤ (ε / 2) * |t - x| := by
      rw [← hsub]; exact (Cx.abs_im_le _).trans (by rwa [hdx] at hbd)
    rw [abs_of_nonneg (by positivity)]
    simp only [smul_eq_mul, Real.norm_eq_abs]
    have hne : |t - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr htx)
    calc |t - x|⁻¹ * |(H ⟨t, y⟩).im - (H ⟨x, y⟩).im - (t - x) * d.im|
        ≤ |t - x|⁻¹ * ((ε / 2) * |t - x|) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp [hne]
      _ < ε := by linarith
  exact ⟨hre, him⟩

lemma hasCxDerivAt_to_partial_y {H : Cx → Cx} {d : Cx} {x y : ℝ}
    (h : HasCxDerivAt H d ⟨x, y⟩) :
    HasDerivAt (fun s => (H ⟨x, s⟩).re) (-d.im) y ∧ HasDerivAt (fun s => (H ⟨x, s⟩).im) d.re y := by
  have hre : HasDerivAt (fun s => (H ⟨x, s⟩).re) (-d.im) y := by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hprop⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢; rw [sub_zero]
    by_cases hsy : s = y
    · subst hsy; simpa using hε
    have hdy : (⟨x, s⟩ - ⟨x, y⟩ : Cx).abs = |s - y| := by
      have : (⟨x, s⟩ - ⟨x, y⟩ : Cx) = Cx.I * Cx.ofReal (s - y) := by ext <;> simp
      rw [this, Cx.abs_mul, Cx.abs_ofReal]
      have hI : Cx.I.abs = 1 := by simp [Cx.abs, Cx.normSq]
      rw [hI, one_mul]
    have hbd := hprop ⟨x, s⟩ (by rwa [hdy])
    have hsub : (H ⟨x, s⟩ - H ⟨x, y⟩ - d * (⟨x, s⟩ - ⟨x, y⟩)).re =
        (H ⟨x, s⟩).re - (H ⟨x, y⟩).re - (s - y) * (-d.im) := by
      simp only [Cx.sub_re, Cx.mul_re, Cx.sub_im, sub_self, mul_zero, zero_sub]; ring
    have hle : |(H ⟨x, s⟩).re - (H ⟨x, y⟩).re - (s - y) * (-d.im)| ≤ (ε / 2) * |s - y| := by
      rw [← hsub]; exact (Cx.abs_re_le _).trans (by rwa [hdy] at hbd)
    rw [abs_of_nonneg (by positivity)]
    simp only [smul_eq_mul, Real.norm_eq_abs]
    have hne : |s - y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hsy)
    calc |s - y|⁻¹ * |(H ⟨x, s⟩).re - (H ⟨x, y⟩).re - (s - y) * (-d.im)|
        ≤ |s - y|⁻¹ * ((ε / 2) * |s - y|) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp [hne]
      _ < ε := by linarith
  have him : HasDerivAt (fun s => (H ⟨x, s⟩).im) d.re y := by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hprop⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢; rw [sub_zero]
    by_cases hsy : s = y
    · subst hsy; simpa using hε
    have hdy : (⟨x, s⟩ - ⟨x, y⟩ : Cx).abs = |s - y| := by
      have : (⟨x, s⟩ - ⟨x, y⟩ : Cx) = Cx.I * Cx.ofReal (s - y) := by ext <;> simp
      rw [this, Cx.abs_mul, Cx.abs_ofReal]
      have hI : Cx.I.abs = 1 := by simp [Cx.abs, Cx.normSq]
      rw [hI, one_mul]
    have hbd := hprop ⟨x, s⟩ (by rwa [hdy])
    have hsub : (H ⟨x, s⟩ - H ⟨x, y⟩ - d * (⟨x, s⟩ - ⟨x, y⟩)).im =
        (H ⟨x, s⟩).im - (H ⟨x, y⟩).im - (s - y) * d.re := by
      simp only [Cx.sub_im, Cx.mul_im, Cx.sub_re, sub_self, mul_zero, add_zero]; ring
    have hle : |(H ⟨x, s⟩).im - (H ⟨x, y⟩).im - (s - y) * d.re| ≤ (ε / 2) * |s - y| := by
      rw [← hsub]; exact (Cx.abs_im_le _).trans (by rwa [hdy] at hbd)
    rw [abs_of_nonneg (by positivity)]
    simp only [smul_eq_mul, Real.norm_eq_abs]
    have hne : |s - y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hsy)
    calc |s - y|⁻¹ * |(H ⟨x, s⟩).im - (H ⟨x, y⟩).im - (s - y) * d.re|
        ≤ |s - y|⁻¹ * ((ε / 2) * |s - y|) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 2 := by field_simp [hne]
      _ < ε := by linarith
  exact ⟨hre, him⟩

/-- C¹ Cauchy Rectangle Theorem proved in 15 lines from 2D Fubini + 1D FTC. -/
theorem cauchy_rect_eq_zero {H H' : Cx → Cx} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hHre : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).re) (Set.Icc a b ×ˢ Set.Icc c d))
    (hHim : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).im) (Set.Icc a b ×ˢ Set.Icc c d))
    (hH're : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).re) (Set.Icc a b ×ˢ Set.Icc c d))
    (hH'im : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).im) (Set.Icc a b ×ˢ Set.Icc c d))
    (hderiv : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasCxDerivAt H (H' ⟨x, y⟩) ⟨x, y⟩) :
    cRInt a b (fun x => H ⟨x, c⟩) - cRInt a b (fun x => H ⟨x, d⟩) +
      Cx.I * cRInt c d (fun y => H ⟨b, y⟩) - Cx.I * cRInt c d (fun y => H ⟨a, y⟩) = 0 := by
  -- Real part of LHS = ∫_a^b (Re H(x,c) - Re H(x,d)) dx - ∫_c^d (Im H(b,y) - Im H(a,y)) dy
  -- By FTC: Re H(x,d) - Re H(x,c) = ∫_c^d (-Im H'(x,y)) dy, and Im H(b,y) - Im H(a,y) = ∫_a^b Im H'(x,y) dx
  have h1 : ∀ x ∈ Set.Icc a b,
      rInt c d (fun y => (H' ⟨x, y⟩).im) = -((H ⟨x, d⟩).re - (H ⟨x, c⟩).re) := by
    intro x hx
    have hftc := hasRInt_of_hasDerivAt hcd
      (hH'im.neg.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩)
      (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩)
      (fun y hy => (hasCxDerivAt_to_partial_y (hderiv x hx y (Set.Ioo_subset_Icc_self hy))).1)
    have hneg := hasRInt_neg hftc
    simpa using rInt_eq_of_hasRInt hneg
  have h2 : ∀ y ∈ Set.Icc c d,
      rInt a b (fun x => (H' ⟨x, y⟩).im) = (H ⟨b, y⟩).im - (H ⟨a, y⟩).im := by
    intro y hy
    have hftc := hasRInt_of_hasDerivAt hab
      (hH'im.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩)
      (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩)
      (fun x hx => (hasCxDerivAt_to_partial_x (hderiv x (Set.Ioo_subset_Icc_self hx) y hy)).2)
    exact rInt_eq_of_hasRInt hftc
  have h3 : ∀ x ∈ Set.Icc a b,
      rInt c d (fun y => (H' ⟨x, y⟩).re) = (H ⟨x, d⟩).im - (H ⟨x, c⟩).im := by
    intro x hx
    have hftc := hasRInt_of_hasDerivAt hcd
      (hH're.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩)
      (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩)
      (fun y hy => (hasCxDerivAt_to_partial_y (hderiv x hx y (Set.Ioo_subset_Icc_self hy))).2)
    exact rInt_eq_of_hasRInt hftc
  have h4 : ∀ y ∈ Set.Icc c d,
      rInt a b (fun x => (H' ⟨x, y⟩).re) = (H ⟨b, y⟩).re - (H ⟨a, y⟩).re := by
    intro y hy
    have hftc := hasRInt_of_hasDerivAt hab
      (hH're.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩)
      (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩)
      (fun x hx => (hasCxDerivAt_to_partial_x (hderiv x (Set.Ioo_subset_Icc_self hx) y hy)).1)
    exact rInt_eq_of_hasRInt hftc
  have hfub_im := rInt_swap_of_continuousOn hab hcd hH'im
  have hfub_re := rInt_swap_of_continuousOn hab hcd hH're
  have hint_hc_re : RIntegrable (fun x => (H ⟨x, c⟩).re) a b :=
    rIntegrable_of_continuousOn hab (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, le_rfl, hcd⟩)
  have hint_hd_re : RIntegrable (fun x => (H ⟨x, d⟩).re) a b :=
    rIntegrable_of_continuousOn hab (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hcd, le_rfl⟩)
  have hint_hc_im : RIntegrable (fun x => (H ⟨x, c⟩).im) a b :=
    rIntegrable_of_continuousOn hab (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, le_rfl, hcd⟩)
  have hint_hd_im : RIntegrable (fun x => (H ⟨x, d⟩).im) a b :=
    rIntegrable_of_continuousOn hab (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hcd, le_rfl⟩)
  have hint_hb_re : RIntegrable (fun y => (H ⟨b, y⟩).re) c d :=
    rIntegrable_of_continuousOn hcd (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨hab, le_rfl⟩, hy⟩)
  have hint_ha_re : RIntegrable (fun y => (H ⟨a, y⟩).re) c d :=
    rIntegrable_of_continuousOn hcd (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨le_rfl, hab⟩, hy⟩)
  have hint_hb_im : RIntegrable (fun y => (H ⟨b, y⟩).im) c d :=
    rIntegrable_of_continuousOn hcd (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨hab, le_rfl⟩, hy⟩)
  have hint_ha_im : RIntegrable (fun y => (H ⟨a, y⟩).im) c d :=
    rIntegrable_of_continuousOn hcd (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨le_rfl, hab⟩, hy⟩)
  have hL_im : rInt a b (fun x => rInt c d (fun y => (H' ⟨x, y⟩).im)) =
      rInt a b (fun x => (H ⟨x, c⟩).re) - rInt a b (fun x => (H ⟨x, d⟩).re) := by
    have heq := hasRInt_congr hab (g := fun x => rInt c d (fun y => (H' ⟨x, y⟩).im)) (fun x hx => by
      change (H ⟨x, c⟩).re - (H ⟨x, d⟩).re = rInt c d (fun y => (H' ⟨x, y⟩).im)
      have h1x := h1 x (Set.Ioo_subset_Icc_self hx)
      linarith) (hasRInt_sub (hasRInt_rInt hint_hc_re) (hasRInt_rInt hint_hd_re))
    exact rInt_eq_of_hasRInt heq
  have hR_im : rInt c d (fun y => rInt a b (fun x => (H' ⟨x, y⟩).im)) =
      rInt c d (fun y => (H ⟨b, y⟩).im) - rInt c d (fun y => (H ⟨a, y⟩).im) := by
    have heq := hasRInt_congr hcd (fun y hy => (h2 y (Set.Ioo_subset_Icc_self hy)).symm)
      (hasRInt_sub (hasRInt_rInt hint_hb_im) (hasRInt_rInt hint_ha_im))
    exact rInt_eq_of_hasRInt heq
  have hL_re : rInt a b (fun x => rInt c d (fun y => (H' ⟨x, y⟩).re)) =
      rInt a b (fun x => (H ⟨x, d⟩).im) - rInt a b (fun x => (H ⟨x, c⟩).im) := by
    have heq := hasRInt_congr hab (fun x hx => (h3 x (Set.Ioo_subset_Icc_self hx)).symm)
      (hasRInt_sub (hasRInt_rInt hint_hd_im) (hasRInt_rInt hint_hc_im))
    exact rInt_eq_of_hasRInt heq
  have hR_re : rInt c d (fun y => rInt a b (fun x => (H' ⟨x, y⟩).re)) =
      rInt c d (fun y => (H ⟨b, y⟩).re) - rInt c d (fun y => (H ⟨a, y⟩).re) := by
    have heq := hasRInt_congr hcd (fun y hy => (h4 y (Set.Ioo_subset_Icc_self hy)).symm)
      (hasRInt_sub (hasRInt_rInt hint_hb_re) (hasRInt_rInt hint_ha_re))
    exact rInt_eq_of_hasRInt heq
  ext
  · simp only [cRInt, Cx.sub_re, Cx.add_re, Cx.mul_re, Cx.I_re, Cx.I_im, zero_mul, one_mul,
      zero_sub, Cx.zero_re]
    linarith [hL_im, hR_im, hfub_im]
  · simp only [cRInt, Cx.sub_im, Cx.add_im, Cx.mul_im, Cx.I_re, Cx.I_im, zero_mul, one_mul,
      Cx.zero_im]
    linarith [hL_re, hR_re, hfub_re]

/-- Cauchy Rectangle Theorem with one removable interior singularity `z₀ = ⟨x₀, y₀⟩`. -/
theorem cauchy_rect_eq_zero_off_point {H H' : Cx → Cx} {a b c d x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hy₀ : y₀ ∈ Set.Ioo c d)
    (hHre : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).re) (Set.Icc a b ×ˢ Set.Icc c d))
    (hHim : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).im) (Set.Icc a b ×ˢ Set.Icc c d))
    (hH're : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).re) ((Set.Icc a b ×ˢ Set.Icc c d) \ {(x₀, y₀)}))
    (hH'im : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).im) ((Set.Icc a b ×ˢ Set.Icc c d) \ {(x₀, y₀)}))
    (hderiv : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, (x, y) ≠ (x₀, y₀) →
      HasCxDerivAt H (H' ⟨x, y⟩) ⟨x, y⟩) :
    cRInt a b (fun x => H ⟨x, c⟩) - cRInt a b (fun x => H ⟨x, d⟩) +
      Cx.I * cRInt c d (fun y => H ⟨b, y⟩) - Cx.I * cRInt c d (fun y => H ⟨a, y⟩) = 0 := by
  have hab : a ≤ b := (hx₀.1.trans hx₀.2).le
  have hcd : c ≤ d := (hy₀.1.trans hy₀.2).le
  -- Bound |H| ≤ M on the compact rectangle
  obtain ⟨M1, hM1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hHre
  obtain ⟨M2, hM2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hHim
  set M : ℝ := max M1 0 + max M2 0 + 1
  have hM_pos : 0 < M := by positivity
  have hH_bd : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, (H ⟨x, y⟩).abs ≤ M := fun x hx y hy => by
    have hr := hM1 (x, y) ⟨hx, hy⟩; rw [Real.norm_eq_abs] at hr
    have hi := hM2 (x, y) ⟨hx, hy⟩; rw [Real.norm_eq_abs] at hi
    have hsq : (H ⟨x, y⟩).normSq ≤ M ^ 2 := by
      unfold Cx.normSq
      have h1 : |(H ⟨x, y⟩).re| ≤ max M1 0 := hr.trans (le_max_left _ _)
      have h2 : |(H ⟨x, y⟩).im| ≤ max M2 0 := hi.trans (le_max_left _ _)
      have h1' : (H ⟨x, y⟩).re ^ 2 ≤ (max M1 0) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2' : (H ⟨x, y⟩).im ^ 2 ≤ (max M2 0) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith [le_max_right M1 0, le_max_right M2 0]
    exact Real.sqrt_le_iff.mpr ⟨hM_pos.le, hsq⟩
  set B := cRInt a b (fun x => H ⟨x, c⟩) - cRInt a b (fun x => H ⟨x, d⟩) +
      Cx.I * cRInt c d (fun y => H ⟨b, y⟩) - Cx.I * cRInt c d (fun y => H ⟨a, y⟩)
  -- For every small ε > 0, split into 4 sub-rectangles avoiding (x₀, y₀) to prove B.abs ≤ 8 * M * ε!
  have hsmall : ∀ ε > 0, ε < min (min (x₀ - a) (b - x₀)) (min (y₀ - c) (d - y₀)) →
      B.abs ≤ 8 * M * ε := by
    intro ε hε hε_lt
    have hx1 : a < x₀ - ε := by linarith [hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))]
    have hx2 : x₀ + ε < b := by linarith [hε_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))]
    have hy1 : c < y₀ - ε := by linarith [hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
    have hy2 : y₀ + ε < d := by linarith [hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
    -- Helper to apply cauchy_rect_eq_zero on any sub-rectangle avoiding (x₀, y₀)
    have hrect : ∀ a' b' c' d', a ≤ a' → a' ≤ b' → b' ≤ b → c ≤ c' → c' ≤ d' → d' ≤ d →
        (∀ x ∈ Set.Icc a' b', ∀ y ∈ Set.Icc c' d', (x, y) ≠ (x₀, y₀)) →
        cRInt a' b' (fun x => H ⟨x, c'⟩) - cRInt a' b' (fun x => H ⟨x, d'⟩) +
          Cx.I * cRInt c' d' (fun y => H ⟨b', y⟩) - Cx.I * cRInt c' d' (fun y => H ⟨a', y⟩) = 0 := by
      intro a' b' c' d' ha' hab' hb' hc' hcd' hd' havoid
      have hsub : Set.Icc a' b' ×ˢ Set.Icc c' d' ⊆ Set.Icc a b ×ˢ Set.Icc c d :=
        Set.prod_mono (Set.Icc_subset_Icc ha' hb') (Set.Icc_subset_Icc hc' hd')
      have hsub_diff : Set.Icc a' b' ×ˢ Set.Icc c' d' ⊆ (Set.Icc a b ×ˢ Set.Icc c d) \ {(x₀, y₀)} :=
        fun p hp => ⟨hsub hp, by intro heq; exact havoid p.1 hp.1 p.2 hp.2 (Set.mem_singleton_iff.mp heq)⟩
      exact cauchy_rect_eq_zero hab' hcd' (hHre.mono hsub) (hHim.mono hsub)
        (hH're.mono hsub_diff) (hH'im.mono hsub_diff)
        (fun x hx y hy => hderiv x (Set.Icc_subset_Icc ha' hb' hx) y (Set.Icc_subset_Icc hc' hd' hy) (havoid x hx y hy))
    have hLeft := hrect a (x₀ - ε) c d le_rfl hx1.le (by linarith) le_rfl hcd le_rfl
      (fun x hx _ _ heq => by have := congrArg Prod.fst heq; linarith [hx.2])
    have hRight := hrect (x₀ + ε) b c d (by linarith) hx2.le le_rfl le_rfl hcd le_rfl
      (fun x hx _ _ heq => by have := congrArg Prod.fst heq; linarith [hx.1])
    have hBot := hrect (x₀ - ε) (x₀ + ε) c (y₀ - ε) hx1.le (by linarith) hx2.le le_rfl hy1.le (by linarith)
      (fun _ _ y hy heq => by have := congrArg Prod.snd heq; linarith [hy.2])
    have hTop := hrect (x₀ - ε) (x₀ + ε) (y₀ + ε) d hx1.le (by linarith) hx2.le (by linarith) hy2.le le_rfl
      (fun _ _ y hy heq => by have := congrArg Prod.snd heq; linarith [hy.1])
    -- Split the outer horizontal and vertical integrals at x₀-ε, x₀+ε and y₀-ε, y₀+ε
    have hsplit_x : ∀ y ∈ Set.Icc c d,
        cRInt a b (fun x => H ⟨x, y⟩) =
          cRInt a (x₀ - ε) (fun x => H ⟨x, y⟩) +
          cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y⟩) +
          cRInt (x₀ + ε) b (fun x => H ⟨x, y⟩) := by
      intro y hy
      have hc1 : ContinuousOn (fun x => (H ⟨x, y⟩).re) (Set.Icc a b) :=
        hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩
      have hc2 : ContinuousOn (fun x => (H ⟨x, y⟩).im) (Set.Icc a b) :=
        hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, hy⟩
      ext
      · simp only [cRInt, Cx.add_re]
        rw [rInt_add_adjacent_of_continuousOn hx1.le (by linarith) (hc1.mono (Set.Icc_subset_Icc_right hx2.le)),
          rInt_add_adjacent_of_continuousOn (by linarith) hx2.le hc1]
      · simp only [cRInt, Cx.add_im]
        rw [rInt_add_adjacent_of_continuousOn hx1.le (by linarith) (hc2.mono (Set.Icc_subset_Icc_right hx2.le)),
          rInt_add_adjacent_of_continuousOn (by linarith) hx2.le hc2]
    have hsplit_y : ∀ x ∈ Set.Icc a b,
        cRInt c d (fun y => H ⟨x, y⟩) =
          cRInt c (y₀ - ε) (fun y => H ⟨x, y⟩) +
          cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x, y⟩) +
          cRInt (y₀ + ε) d (fun y => H ⟨x, y⟩) := by
      intro x hx
      have hc1 : ContinuousOn (fun y => (H ⟨x, y⟩).re) (Set.Icc c d) :=
        hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
      have hc2 : ContinuousOn (fun y => (H ⟨x, y⟩).im) (Set.Icc c d) :=
        hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
      ext
      · simp only [cRInt, Cx.add_re]
        rw [rInt_add_adjacent_of_continuousOn hy1.le (by linarith) (hc1.mono (Set.Icc_subset_Icc_right hy2.le)),
          rInt_add_adjacent_of_continuousOn (by linarith) hy2.le hc1]
      · simp only [cRInt, Cx.add_im]
        rw [rInt_add_adjacent_of_continuousOn hy1.le (by linarith) (hc2.mono (Set.Icc_subset_Icc_right hy2.le)),
          rInt_add_adjacent_of_continuousOn (by linarith) hy2.le hc2]
    have hB_eq : B =
        cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ - ε⟩) -
        cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ + ε⟩) +
        Cx.I * cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ + ε, y⟩) -
        Cx.I * cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ - ε, y⟩) := by
      dsimp only [B]
      rw [hsplit_x c ⟨le_rfl, hcd⟩, hsplit_x d ⟨hcd, le_rfl⟩]
      have hsy1 := hsplit_y (x₀ - ε) ⟨hx1.le, by linarith⟩
      have hsy2 := hsplit_y (x₀ + ε) ⟨by linarith, hx2.le⟩
      linear_combination hLeft + hRight + hBot + hTop - Cx.I * hsy1 + Cx.I * hsy2
    rw [hB_eq]
    have hI_abs : Cx.I.abs = 1 := by simp [Cx.abs, Cx.normSq]
    have hlen_x : (x₀ + ε) - (x₀ - ε) = 2 * ε := by ring
    have hlen_y : (y₀ + ε) - (y₀ - ε) = 2 * ε := by ring
    have hb1 : (cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ - ε⟩)).abs ≤ M * (2 * ε) := by
      have hsub := Set.Icc_subset_Icc hx1.le (show x₀ + ε ≤ b by linarith)
      have h := abs_cRInt_le_const (by linarith : x₀ - ε ≤ x₀ + ε)
        (rIntegrable_of_continuousOn (by linarith) (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hsub hx, hy1.le, by linarith⟩))
        (rIntegrable_of_continuousOn (by linarith) (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hsub hx, hy1.le, by linarith⟩))
        (fun x hx => hH_bd x (hsub hx) (y₀ - ε) ⟨hy1.le, by linarith⟩)
      rwa [hlen_x] at h
    have hb2 : (cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ + ε⟩)).abs ≤ M * (2 * ε) := by
      have hsub := Set.Icc_subset_Icc hx1.le (show x₀ + ε ≤ b by linarith)
      have h := abs_cRInt_le_const (by linarith : x₀ - ε ≤ x₀ + ε)
        (rIntegrable_of_continuousOn (by linarith) (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hsub hx, by linarith, hy2.le⟩))
        (rIntegrable_of_continuousOn (by linarith) (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hsub hx, by linarith, hy2.le⟩))
        (fun x hx => hH_bd x (hsub hx) (y₀ + ε) ⟨by linarith, hy2.le⟩)
      rwa [hlen_x] at h
    have hb3 : (cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ + ε, y⟩)).abs ≤ M * (2 * ε) := by
      have hsub := Set.Icc_subset_Icc hy1.le (show y₀ + ε ≤ d by linarith)
      have h := abs_cRInt_le_const (by linarith : y₀ - ε ≤ y₀ + ε)
        (rIntegrable_of_continuousOn (by linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨by linarith, hx2.le⟩, hsub hy⟩))
        (rIntegrable_of_continuousOn (by linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨by linarith, hx2.le⟩, hsub hy⟩))
        (fun y hy => hH_bd (x₀ + ε) ⟨by linarith, hx2.le⟩ y (hsub hy))
      rwa [hlen_y] at h
    have hb4 : (cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ - ε, y⟩)).abs ≤ M * (2 * ε) := by
      have hsub := Set.Icc_subset_Icc hy1.le (show y₀ + ε ≤ d by linarith)
      have h := abs_cRInt_le_const (by linarith : y₀ - ε ≤ y₀ + ε)
        (rIntegrable_of_continuousOn (by linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨hx1.le, by linarith⟩, hsub hy⟩))
        (rIntegrable_of_continuousOn (by linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨⟨hx1.le, by linarith⟩, hsub hy⟩))
        (fun y hy => hH_bd (x₀ - ε) ⟨hx1.le, by linarith⟩ y (hsub hy))
      rwa [hlen_y] at h
    set z1 := cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ - ε⟩)
    set z2 := cRInt (x₀ - ε) (x₀ + ε) (fun x => H ⟨x, y₀ + ε⟩)
    set z3 := cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ + ε, y⟩)
    set z4 := cRInt (y₀ - ε) (y₀ + ε) (fun y => H ⟨x₀ - ε, y⟩)
    have htri1 := Cx.abs_add_le (z1 - z2 + Cx.I * z3) (-(Cx.I * z4))
    have htri2 := Cx.abs_add_le (z1 - z2) (Cx.I * z3)
    have htri3 := Cx.abs_add_le z1 (-z2)
    have hsub1 : z1 - z2 + Cx.I * z3 - Cx.I * z4 = (z1 - z2 + Cx.I * z3) + -(Cx.I * z4) := sub_eq_add_neg _ _
    have hsub2 : z1 - z2 = z1 + -z2 := sub_eq_add_neg _ _
    rw [hsub1]
    rw [Cx.abs_neg, Cx.abs_mul, hI_abs, one_mul] at htri1
    rw [Cx.abs_mul, hI_abs, one_mul] at htri2
    rw [← hsub2, Cx.abs_neg] at htri3
    linarith
  have hB0 : B.abs = 0 := by
    by_contra hne
    have hpos : 0 < B.abs := lt_of_le_of_ne (Cx.abs_nonneg B) (Ne.symm hne)
    set m := min (min (x₀ - a) (b - x₀)) (min (y₀ - c) (d - y₀))
    have hm : 0 < m := lt_min (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2))
      (lt_min (sub_pos.mpr hy₀.1) (sub_pos.mpr hy₀.2))
    set ε := min (m / 2) (B.abs / (16 * M))
    have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
    have hε_lt : ε < m := (min_le_left _ _).trans_lt (by linarith)
    have hle := hsmall ε hε_pos hε_lt
    have hle2 : 8 * M * ε ≤ B.abs / 2 := by
      have : ε ≤ B.abs / (16 * M) := min_le_right _ _
      calc 8 * M * ε ≤ 8 * M * (B.abs / (16 * M)) := by gcongr
        _ = B.abs / 2 := by field_simp [hM_pos.ne']; ring
    linarith
  exact Cx.abs_eq_zero.mp hB0

/-! ### Improper 1D Integrals on `ℝ` and `[a, ∞)` -/

/-- Predicate for an improper symmetric integral `∫_{-∞}^∞ f(x) dx = I`. -/
def HasImpInt (f : ℝ → ℝ) (I : ℝ) : Prop :=
  (∀ R : ℝ, 0 < R → RIntegrable f (-R) R) ∧ Tendsto (fun R : ℝ => rInt (-R) R f) atTop (𝓝 I)

def ImpIntegrable (f : ℝ → ℝ) : Prop := ∃ I : ℝ, HasImpInt f I

noncomputable def impInt (f : ℝ → ℝ) : ℝ :=
  open Classical in
  if h : ImpIntegrable f then Classical.choose h else 0

lemma hasImpInt_unique {f : ℝ → ℝ} {I J : ℝ} (hI : HasImpInt f I) (hJ : HasImpInt f J) : I = J :=
  tendsto_nhds_unique hI.2 hJ.2

lemma hasImpInt_impInt {f : ℝ → ℝ} (h : ImpIntegrable f) : HasImpInt f (impInt f) := by
  classical
  simp only [impInt, dif_pos h]
  exact Classical.choose_spec h

lemma impInt_eq_of_hasImpInt {f : ℝ → ℝ} {I : ℝ} (h : HasImpInt f I) : impInt f = I :=
  hasImpInt_unique (hasImpInt_impInt ⟨I, h⟩) h

lemma hasImpInt_add {f g : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I) (hg : HasImpInt g J) :
    HasImpInt (fun x => f x + g x) (I + J) := by
  refine ⟨fun R hR => ⟨_, hasRInt_add (hasRInt_rInt (hf.1 R hR)) (hasRInt_rInt (hg.1 R hR))⟩, ?_⟩
  refine (hf.2.add hg.2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (rInt_eq_of_hasRInt (hasRInt_add (hasRInt_rInt (hf.1 R hR)) (hasRInt_rInt (hg.1 R hR)))).symm

lemma hasImpInt_sub {f g : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I) (hg : HasImpInt g J) :
    HasImpInt (fun x => f x - g x) (I - J) := by
  refine ⟨fun R hR => ⟨_, hasRInt_sub (hasRInt_rInt (hf.1 R hR)) (hasRInt_rInt (hg.1 R hR))⟩, ?_⟩
  refine (hf.2.sub hg.2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (rInt_eq_of_hasRInt (hasRInt_sub (hasRInt_rInt (hf.1 R hR)) (hasRInt_rInt (hg.1 R hR)))).symm

lemma hasImpInt_const_mul {f : ℝ → ℝ} {I : ℝ} (c : ℝ) (hf : HasImpInt f I) :
    HasImpInt (fun x => c * f x) (c * I) := by
  refine ⟨fun R hR => ⟨_, hasRInt_const_mul c (hasRInt_rInt (hf.1 R hR))⟩, ?_⟩
  refine (hf.2.const_mul c).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (rInt_eq_of_hasRInt (hasRInt_const_mul c (hasRInt_rInt (hf.1 R hR)))).symm

lemma hasImpInt_neg {f : ℝ → ℝ} {I : ℝ} (hf : HasImpInt f I) :
    HasImpInt (fun x => -f x) (-I) := by
  simpa using hasImpInt_const_mul (-1) hf

lemma hasImpInt_mono {f g : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I) (hg : HasImpInt g J)
    (hle : ∀ x, f x ≤ g x) : I ≤ J := by
  refine le_of_tendsto_of_tendsto hf.2 hg.2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact hasRInt_mono (by linarith) (hasRInt_rInt (hf.1 R hR)) (hasRInt_rInt (hg.1 R hR)) (fun x _ => hle x)

lemma abs_hasImpInt_le {f : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I)
    (habs : HasImpInt (fun x => |f x|) J) : |I| ≤ J := by
  exact abs_le.mpr ⟨by linarith [hasImpInt_mono (hasImpInt_neg hf) habs (fun x => neg_le_abs (f x))],
    hasImpInt_mono hf habs (fun x => le_abs_self (f x))⟩

lemma hasImpInt_neg_arg {f : ℝ → ℝ} {I : ℝ} (hf : HasImpInt f I) :
    HasImpInt (fun x => f (-x)) I := by
  have h1 : ∀ R : ℝ, 0 < R → HasRInt (fun x => f (-x)) (-R) R (rInt (-R) R f) := fun R hR => by
    have := hasRInt_neg_arg (a := -R) (b := R) (by simpa using hasRInt_rInt (hf.1 R hR))
    exact this
  refine ⟨fun R hR => ⟨_, h1 R hR⟩, ?_⟩
  refine hf.2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (rInt_eq_of_hasRInt (h1 R hR)).symm

/-- Derivative of `t ↦ -t⁻¹` is `(x^2)⁻¹` for `x ≠ 0`. -/
lemma hasDerivAt_neg_inv {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := by
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
  intro ε hε
  have hx_abs : 0 < |x| := abs_pos.mpr hx
  refine ⟨min (|x| / 2) (ε * |x| ^ 3 / 2), lt_min (by positivity) (by positivity), fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢; rw [sub_zero]
  by_cases hyx : y = x
  · subst hyx; simpa using hε
  have hy_half : |x| / 2 ≤ |y| := by
    have h1 : |y - x| < |x| / 2 := hy.trans_le (min_le_left _ _)
    have h2 : |x| - |y| ≤ |x - y| := abs_sub_abs_le_abs_sub x y
    rw [abs_sub_comm] at h2; linarith
  have hy0 : y ≠ 0 := abs_pos.mp (by linarith)
  have hdiff : (-y⁻¹) - (-x⁻¹) - (y - x) * (x ^ 2)⁻¹ = -((y - x) ^ 2 / (y * x ^ 2)) := by
    field_simp [hx, hy0]; ring
  rw [abs_of_nonneg (by positivity)]
  simp only [smul_eq_mul, Real.norm_eq_abs, hdiff, abs_neg, abs_div, abs_pow, abs_mul]
  have hne : |y - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hyx)
  have hsimp : |y - x|⁻¹ * (|y - x| ^ 2 / (|y| * |x| ^ 2)) = |y - x| / (|y| * |x| ^ 2) := by
    field_simp [hne, abs_ne_zero.mpr hx, abs_ne_zero.mpr hy0]
  rw [hsimp]
  have hlt2 : |y - x| < ε * |x| ^ 3 / 2 := hy.trans_le (min_le_right _ _)
  have hden : |x| ^ 3 / 2 ≤ |y| * |x| ^ 2 := by
    have : (|x| / 2) * |x| ^ 2 ≤ |y| * |x| ^ 2 := mul_le_mul_of_nonneg_right hy_half (sq_nonneg _)
    linarith
  calc |y - x| / (|y| * |x| ^ 2) ≤ |y - x| / (|x| ^ 3 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    _ < (ε * |x| ^ 3 / 2) / (|x| ^ 3 / 2) :=
        div_lt_div_of_pos_right hlt2 (by positivity)
    _ = ε := by
        have hx3 : |x| ^ 3 / 2 ≠ 0 := by positivity
        field_simp [hx3]

/-- Exact integral `rInt a b (1 / x^2) = 1 / a - 1 / b` for `0 < a ≤ b` via FTC on `-x⁻¹`. -/
lemma hasRInt_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    HasRInt (fun x : ℝ => (x ^ 2)⁻¹) a b (a⁻¹ - b⁻¹) := by
  have hF : ∀ x ∈ Set.Icc a b, HasDerivAt (fun t : ℝ => -t⁻¹) (x ^ 2)⁻¹ x := fun x hx =>
    hasDerivAt_neg_inv (ha.trans_le hx.1).ne'
  have hFc : ContinuousOn (fun t : ℝ => -t⁻¹) (Set.Icc a b) := fun x hx =>
    (hF x hx).continuousAt.continuousWithinAt
  have hfc : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Icc a b) :=
    (continuousOn_pow 2).inv₀ fun x hx => pow_ne_zero 2 (ha.trans_le hx.1).ne'
  have h := hasRInt_of_hasDerivAt hab hfc hFc (fun x hx => hF x (Set.Ioo_subset_Icc_self hx))
  simpa [sub_neg_eq_add, add_comm] using h

/-- Improper integrability and quantitative tail bound from a `1 / x^2` tail majorant,
assuming interval additivity on bounded intervals. -/
theorem impIntegrable_of_tail_inv_sq {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hint : ∀ a b : ℝ, a ≤ b → RIntegrable f a b)
    (hadd : ∀ a c b : ℝ, a ≤ c → c ≤ b → rInt a c f + rInt c b f = rInt a b f)
    (htail : ∀ x : ℝ, 1 ≤ |x| → |f x| ≤ M / x ^ 2) :
    ImpIntegrable f ∧ ∀ R : ℝ, 1 ≤ R → |impInt f - rInt (-R) R f| ≤ 2 * M / R := by
  have hdiff_bd : ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → R₁ ≤ R₂ →
      |rInt (-R₂) R₂ f - rInt (-R₁) R₁ f| ≤ 2 * M / R₁ := by
    intro R₁ R₂ hR1 hR12
    have hsplit : rInt (-R₂) R₂ f - rInt (-R₁) R₁ f = rInt (-R₂) (-R₁) f + rInt R₁ R₂ f := by
      have h1 := hadd (-R₂) (-R₁) R₂ (by linarith) (by linarith)
      have h2 := hadd (-R₁) R₁ R₂ (by linarith) hR12
      linarith
    rw [hsplit]
    have hR1_pos : 0 < R₁ := by linarith
    have hR2_pos : 0 < R₂ := by linarith
    have hright_abs : |rInt R₁ R₂ f| ≤ M / R₁ := by
      have hM_inv := hasRInt_const_mul M (hasRInt_inv_sq hR1_pos hR12)
      have hle_pos : rInt R₁ R₂ f ≤ M * (R₁⁻¹ - R₂⁻¹) :=
        hasRInt_mono hR12 (hasRInt_rInt (hint R₁ R₂ hR12)) hM_inv fun x hx => by
          have h1 : 1 ≤ |x| := by rw [abs_of_pos (hR1_pos.trans_le hx.1)]; linarith [hx.1]
          simpa [div_eq_mul_inv] using (le_abs_self (f x)).trans (htail x h1)
      have hle_neg : -rInt R₁ R₂ f ≤ M * (R₁⁻¹ - R₂⁻¹) :=
        hasRInt_mono hR12 (hasRInt_neg (hasRInt_rInt (hint R₁ R₂ hR12))) hM_inv fun x hx => by
          have h1 : 1 ≤ |x| := by rw [abs_of_pos (hR1_pos.trans_le hx.1)]; linarith [hx.1]
          simpa [div_eq_mul_inv] using (neg_le_abs (f x)).trans (htail x h1)
      have hbound : M * (R₁⁻¹ - R₂⁻¹) ≤ M / R₁ := by
        rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hR2_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hleft_abs : |rInt (-R₂) (-R₁) f| ≤ M / R₁ := by
      have hneg := hasRInt_neg_arg (a := R₁) (b := R₂) (by simpa using hasRInt_rInt (hint (-R₂) (-R₁) (by linarith)))
      have hM_inv := hasRInt_const_mul M (hasRInt_inv_sq hR1_pos hR12)
      have hle_pos : rInt (-R₂) (-R₁) f ≤ M * (R₁⁻¹ - R₂⁻¹) :=
        hasRInt_mono hR12 hneg hM_inv fun x hx => by
          have h1 : 1 ≤ |-x| := by rw [abs_neg, abs_of_pos (hR1_pos.trans_le hx.1)]; linarith [hx.1]
          have hsq : (-x) ^ 2 = x ^ 2 := neg_sq x
          simpa [div_eq_mul_inv, hsq] using (le_abs_self (f (-x))).trans (htail (-x) h1)
      have hle_neg : -rInt (-R₂) (-R₁) f ≤ M * (R₁⁻¹ - R₂⁻¹) :=
        hasRInt_mono hR12 (hasRInt_neg hneg) hM_inv fun x hx => by
          have h1 : 1 ≤ |-x| := by rw [abs_neg, abs_of_pos (hR1_pos.trans_le hx.1)]; linarith [hx.1]
          have hsq : (-x) ^ 2 = x ^ 2 := neg_sq x
          simpa [div_eq_mul_inv, hsq] using (neg_le_abs (f (-x))).trans (htail (-x) h1)
      have hbound : M * (R₁⁻¹ - R₂⁻¹) ≤ M / R₁ := by
        rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hR2_pos]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc |rInt (-R₂) (-R₁) f + rInt R₁ R₂ f| ≤ |rInt (-R₂) (-R₁) f| + |rInt R₁ R₂ f| := abs_add_le _ _
      _ ≤ M / R₁ + M / R₁ := add_le_add hleft_abs hright_abs
      _ = 2 * M / R₁ := by ring
  -- Cauchy filter on atTop → converges in ℝ
  have hcauchy : CauchySeq (fun n : ℕ => rInt (-(n + 1 : ℝ)) (n + 1 : ℝ) f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hle_case : ∀ p q : ℕ, N ≤ p → p ≤ q →
        |rInt (-(q + 1 : ℝ)) (q + 1 : ℝ) f - rInt (-(p + 1 : ℝ)) (p + 1 : ℝ) f| < ε := by
      intro p q hp hpq
      have h1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg p]
      have h12 : (p : ℝ) + 1 ≤ (q : ℝ) + 1 := by linarith [show (p : ℝ) ≤ q from Nat.cast_le.mpr hpq]
      have hbd := hdiff_bd ((p : ℝ) + 1) ((q : ℝ) + 1) h1 h12
      have hlt : 2 * M / ((p : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hp' : (N : ℝ) < (p : ℝ) + 1 := by
          have : (N : ℝ) ≤ p := Nat.cast_le.mpr hp; linarith
        have hN' : 2 * M < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      exact hbd.trans_lt hlt
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact hle_case m n hm hmn
    · exact hle_case n m hn hnm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Upgrade from integer R to real R → ∞
  have hreal_lim : Tendsto (fun R : ℝ => rInt (-R) R f) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * M / ε)
    refine ⟨max ((max N₁ N₂ : ℕ) + 1 : ℝ) 1, fun R hR => ?_⟩
    set n := Nat.floor R
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
    have hn_ge : max N₁ N₂ + 1 ≤ n := by
      have h1 : ((max N₁ N₂ + 1 : ℕ) : ℝ) ≤ R := by
        have := (le_max_left ((max N₁ N₂ : ℕ) + 1 : ℝ) 1).trans hR
        simpa [Nat.cast_add, Nat.cast_one] using this
      exact Nat.le_floor h1
    have hn_ge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) from Nat.cast_nonneg _]
    have hn_leR : ((n - 1 : ℕ) : ℝ) + 1 ≤ R := by
      have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      rw [hsub]; exact Nat.floor_le (by linarith)
    have hbd1 := hdiff_bd (((n - 1 : ℕ) : ℝ) + 1) R hn_ge1 hn_leR
    have hbd2 : |rInt (-(((n - 1 : ℕ) : ℝ) + 1)) (((n - 1 : ℕ) : ℝ) + 1) f - L| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ (n - 1) (by omega)
    have hbd1_lt : 2 * M / (((n - 1 : ℕ) : ℝ) + 1) < ε / 2 := by
      have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
      rw [hsub, div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
      have hN2' : 4 * M < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
      have hn2 : (N₂ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₂ < n)
      nlinarith
    rw [Real.dist_eq]
    have htri : |rInt (-R) R f - L| ≤
        |rInt (-R) R f - rInt (-(((n - 1 : ℕ) : ℝ) + 1)) (((n - 1 : ℕ) : ℝ) + 1) f| +
        |rInt (-(((n - 1 : ℕ) : ℝ) + 1)) (((n - 1 : ℕ) : ℝ) + 1) f - L| := by
      have : rInt (-R) R f - L =
          (rInt (-R) R f - rInt (-(((n - 1 : ℕ) : ℝ) + 1)) (((n - 1 : ℕ) : ℝ) + 1) f) +
          (rInt (-(((n - 1 : ℕ) : ℝ) + 1)) (((n - 1 : ℕ) : ℝ) + 1) f - L) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  have himp : HasImpInt f L := ⟨fun R hR => hint (-R) R (by linarith), hreal_lim⟩
  refine ⟨⟨L, himp⟩, fun R hR => ?_⟩
  rw [impInt_eq_of_hasImpInt himp]
  have ht : Tendsto (fun R₂ : ℝ => |rInt (-R₂) R₂ f - rInt (-R) R f|) atTop (𝓝 |L - rInt (-R) R f|) :=
    continuous_abs.continuousAt.tendsto.comp (hreal_lim.sub tendsto_const_nhds)
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop R] with R₂ hR₂
  exact hdiff_bd R R₂ hR hR₂

/-- Translation invariance of improper integrals with a `1 / x^2` tail bound. -/
lemma impInt_add_const_of_tail {f : ℝ → ℝ} {M : ℝ} (d : ℝ) (hM : 0 ≤ M)
    (hint : ∀ a b : ℝ, a ≤ b → RIntegrable f a b)
    (hadd : ∀ a c b : ℝ, a ≤ c → c ≤ b → rInt a c f + rInt c b f = rInt a b f)
    (htail : ∀ x : ℝ, 1 ≤ |x| → |f x| ≤ M / x ^ 2) :
    HasImpInt (fun x => f (x + d)) (impInt f) := by
  have hmain := (impIntegrable_of_tail_inv_sq hM hint hadd htail).1
  have hlim := (hasImpInt_impInt hmain).2
  have hshift_eq : ∀ R : ℝ, 0 < R →
      HasRInt (fun x => f (x + d)) (-R) R (rInt (-R + d) (R + d) f) := fun R hR => by
    have h := hasRInt_affine (a := -R) (b := R) (c := 1) (d := d) one_ne_zero
      (by simpa using hasRInt_rInt (hint (-R + d) (R + d) (by linarith)))
    simpa using h
  refine ⟨fun R hR => ⟨_, hshift_eq R hR⟩, ?_⟩
  have hdiff_zero : Tendsto (fun R : ℝ => rInt (-R + d) (R + d) f - rInt (-R) R f) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := exists_nat_gt (|d| + 2 + 2 * M * |d| / ε)
    refine ⟨(R₀ : ℝ), fun R hR => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hR_big : |d| + 2 < R := by
      have : (0 : ℝ) ≤ 2 * M * |d| / ε := by positivity
      linarith
    have hR_sub : 1 ≤ R - |d| := by linarith
    have hbd_seg : ∀ u v : ℝ, u ≤ v → v - u = |d| → (∀ x ∈ Set.Icc u v, R - |d| ≤ |x|) →
        |rInt u v f| ≤ (M / (R - |d|) ^ 2) * |d| := by
      intro u v huv hlen habs
      have h := abs_hasRInt_le_const huv (hasRInt_rInt (hint u v huv)) fun x hx => by
        have hx1 : 1 ≤ |x| := hR_sub.trans (habs x hx)
        have h1 := htail x hx1
        have hsq : (R - |d|) ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs x]; exact pow_le_pow_left₀ (by linarith) (habs x hx) 2
        exact h1.trans (div_le_div_of_nonneg_left hM (by positivity) hsq)
      rwa [hlen] at h
    have hbound_R : |rInt (-R + d) (R + d) f - rInt (-R) R f| ≤ 2 * (M / (R - |d|) ^ 2) * |d| := by
      by_cases hd : 0 ≤ d
      · have habsd : |d| = d := abs_of_nonneg hd
        have h1 := hadd (-R) (-R + d) R (by linarith) (by linarith)
        have h2 := hadd (-R + d) R (R + d) (by linarith) (by linarith)
        have heq : rInt (-R + d) (R + d) f - rInt (-R) R f = rInt R (R + d) f - rInt (-R) (-R + d) f := by linarith
        rw [heq]
        have hb1 := hbd_seg R (R + d) (by linarith) (by rw [habsd]; ring) fun x hx => by
          rw [abs_of_pos (show 0 < x by linarith [hx.1, habsd])]; linarith [hx.1, habsd]
        have hb2 := hbd_seg (-R) (-R + d) (by linarith) (by rw [habsd]; ring) fun x hx => by
          rw [abs_of_neg (show x < 0 by linarith [hx.2, habsd])]; linarith [hx.2, habsd]
        have htri := abs_sub (rInt R (R + d) f) (rInt (-R) (-R + d) f)
        linarith
      · push_neg at hd
        have habsd : |d| = -d := abs_of_neg hd
        have h1 := hadd (-R + d) (-R) (R + d) (by linarith) (by linarith)
        have h2 := hadd (-R) (R + d) R (by linarith) (by linarith)
        have heq : rInt (-R + d) (R + d) f - rInt (-R) R f = rInt (-R + d) (-R) f - rInt (R + d) R f := by linarith
        rw [heq]
        have hb1 := hbd_seg (-R + d) (-R) (by linarith) (by rw [habsd]; ring) fun x hx => by
          rw [abs_of_neg (show x < 0 by linarith [hx.2, habsd])]; linarith [hx.2, habsd]
        have hb2 := hbd_seg (R + d) R (by linarith) (by rw [habsd]; ring) fun x hx => by
          rw [abs_of_pos (show 0 < x by linarith [hx.1, habsd])]; linarith [hx.1, habsd]
        have htri := abs_sub (rInt (-R + d) (-R) f) (rInt (R + d) R f)
        linarith
    have hlt : 2 * (M / (R - |d|) ^ 2) * |d| < ε := by
      have h1 : 2 * M * |d| / ε < R - |d| := by linarith
      have h2 : 2 * M * |d| < (R - |d|) * ε := (div_lt_iff₀ hε).mp h1
      have h3 : R - |d| ≤ (R - |d|) ^ 2 := by nlinarith
      have h4 : 2 * M * |d| < ε * (R - |d|) ^ 2 := by nlinarith
      have hrew : 2 * (M / (R - |d|) ^ 2) * |d| = 2 * M * |d| / (R - |d|) ^ 2 := by ring
      rw [hrew, div_lt_iff₀ (by positivity)]
      exact h4
    exact hbound_R.trans_lt hlt
  have hsum := hdiff_zero.add hlim
  simp only [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h1 := rInt_eq_of_hasRInt (hshift_eq R hR)
  linarith

/-- Scaling invariance of improper integrals for `c ≠ 0`. -/
lemma hasImpInt_const_mul_arg {f : ℝ → ℝ} {c I : ℝ} (hc : c ≠ 0) (hf : HasImpInt f I) :
    HasImpInt (fun x => f (c * x)) (|c|⁻¹ * I) := by
  have hpos_case : ∀ k : ℝ, 0 < k → HasImpInt (fun x => f (k * x)) (k⁻¹ * I) := by
    intro k hk_pos
    have h1 : ∀ R : ℝ, 0 < R → HasRInt (fun x => f (k * x)) (-R) R (k⁻¹ * rInt (-(k * R)) (k * R) f) := by
      intro R hR
      have h := hasRInt_affine (a := -R) (b := R) (c := k) (d := 0) hk_pos.ne'
        (by simpa [mul_neg] using hasRInt_rInt (hf.1 (k * R) (mul_pos hk_pos hR)))
      simpa using h
    refine ⟨fun R hR => ⟨_, h1 R hR⟩, ?_⟩
    have hcomp : Tendsto (fun R : ℝ => k⁻¹ * rInt (-(k * R)) (k * R) f) atTop (𝓝 (k⁻¹ * I)) :=
      (hf.2.comp (tendsto_id.const_mul_atTop hk_pos)).const_mul k⁻¹
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (rInt_eq_of_hasRInt (h1 R hR)).symm
  by_cases hc_pos : 0 < c
  · rw [abs_of_pos hc_pos]; exact hpos_case c hc_pos
  · push_neg at hc_pos
    have hc_neg : c < 0 := lt_of_le_of_ne hc_pos hc
    have hneg_pos : 0 < -c := neg_pos.mpr hc_neg
    have h1 := hasImpInt_neg_arg (hpos_case (-c) hneg_pos)
    have heq : (fun x => f ((-c) * (-x))) = fun x => f (c * x) := by ext x; congr 1; ring
    rw [heq, ← abs_of_neg hc_neg] at h1
    exact h1

/-- Improper integral on `[a, ∞)`. -/
def HasImpIntIci (a : ℝ) (f : ℝ → ℝ) (I : ℝ) : Prop :=
  (∀ R : ℝ, a ≤ R → RIntegrable f a R) ∧ Tendsto (fun R : ℝ => rInt a R f) atTop (𝓝 I)

lemma hasImpIntIci_of_hasDerivAt {F f : ℝ → ℝ} {a L : ℝ}
    (hf : ContinuousOn f (Set.Ici a)) (hFc : ContinuousOn F (Set.Ici a))
    (hFd : ∀ x > a, HasDerivAt F (f x) x) (hlim : Tendsto F atTop (𝓝 L)) :
    HasImpIntIci a f (L - F a) := by
  have h1 : ∀ R : ℝ, a ≤ R → HasRInt f a R (F R - F a) := fun R hR =>
    hasRInt_of_hasDerivAt hR (hf.mono Set.Icc_subset_Ici_self) (hFc.mono Set.Icc_subset_Ici_self)
      (fun x hx => hFd x hx.1)
  refine ⟨fun R hR => ⟨_, h1 R hR⟩, ?_⟩
  refine (hlim.sub tendsto_const_nhds).congr' ?_
  filter_upwards [eventually_ge_atTop a] with R hR
  exact (rInt_eq_of_hasRInt (h1 R hR)).symm

/-- Even function improper integral on `ℝ` equals twice its improper integral on `[0, ∞)`. -/
lemma hasImpInt_of_even_ici {f : ℝ → ℝ} {I : ℝ} (heven : ∀ x, f (-x) = f x)
    (hint : ∀ R : ℝ, 0 < R → RIntegrable f (-R) R)
    (hadd : ∀ R : ℝ, 0 < R → rInt (-R) 0 f + rInt 0 R f = rInt (-R) R f)
    (hici : HasImpIntIci 0 f I) : HasImpInt f (2 * I) := by
  have hneg_eq : ∀ R : ℝ, 0 < R → rInt (-R) 0 f = rInt 0 R f := fun R hR => by
    have h1 := hasRInt_neg_arg (a := -R) (b := 0) (by simpa using hasRInt_rInt (hici.1 R hR.le))
    have h2 : (fun x => f (-x)) = f := funext heven
    rw [h2] at h1
    exact rInt_eq_of_hasRInt h1
  refine ⟨hint, ?_⟩
  refine (hici.2.const_mul 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have h1 := hadd R hR
  have h2 := hneg_eq R hR
  linarith

end OneDimIntegration

/-! ## Section 5: Multivariate Gaussian Expectation, O(q) Invariance, and 2D Cone Limits -/

section GaussianExpectation

/-! ### 5.1 Basic Improper Integral Operations & Cauchy Constant -/

lemma hasImpInt_congr {f g : ℝ → ℝ} {I : ℝ} (hfg : ∀ x, f x = g x) (hf : HasImpInt f I) :
    HasImpInt g I := by
  have hEq : f = g := funext hfg
  rwa [← hEq]

lemma abs_hasRInt_le_of_le {f g : ℝ → ℝ} {a b I J : ℝ} (hab : a ≤ b)
    (hf : HasRInt f a b I) (hg : HasRInt g a b J) (hfg : ∀ x ∈ Set.Icc a b, |f x| ≤ g x) :
    |I| ≤ J := by
  rw [abs_le]
  constructor
  · have hneg : HasRInt (fun x => -g x) a b (-J) := by simpa using hasRInt_const_mul (-1) hg
    exact hasRInt_mono hab hneg hf fun x hx => by linarith [(abs_le.mp (hfg x hx)).1]
  · exact hasRInt_mono hab hf hg fun x hx => (abs_le.mp (hfg x hx)).2

lemma abs_hasImpInt_le_of_le {f g : ℝ → ℝ} {I J : ℝ} (hf : HasImpInt f I) (hg : HasImpInt g J)
    (hfg : ∀ x, |f x| ≤ g x) : |I| ≤ J := by
  rw [abs_le]
  exact ⟨hasImpInt_mono (hasImpInt_neg hg) hf fun x => (abs_le.mp (hfg x)).1,
    hasImpInt_mono hf hg fun x => (abs_le.mp (hfg x)).2⟩

lemma impInt_add {f g : ℝ → ℝ} (hf : ImpIntegrable f) (hg : ImpIntegrable g) :
    impInt (fun x => f x + g x) = impInt f + impInt g :=
  impInt_eq_of_hasImpInt (hasImpInt_add (hasImpInt_impInt hf) (hasImpInt_impInt hg))

lemma impInt_sub {f g : ℝ → ℝ} (hf : ImpIntegrable f) (hg : ImpIntegrable g) :
    impInt (fun x => f x - g x) = impInt f - impInt g :=
  impInt_eq_of_hasImpInt (hasImpInt_sub (hasImpInt_impInt hf) (hasImpInt_impInt hg))

lemma impInt_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : ImpIntegrable f) :
    impInt (fun x => c * f x) = c * impInt f :=
  impInt_eq_of_hasImpInt (hasImpInt_const_mul c (hasImpInt_impInt hf))

lemma impInt_mono {f g : ℝ → ℝ} (hf : ImpIntegrable f) (hg : ImpIntegrable g)
    (hfg : ∀ x, f x ≤ g x) : impInt f ≤ impInt g :=
  hasImpInt_mono (hasImpInt_impInt hf) (hasImpInt_impInt hg) hfg

lemma abs_impInt_le {f g : ℝ → ℝ} (hf : ImpIntegrable f) (hg : ImpIntegrable g)
    (hfg : ∀ x, |f x| ≤ g x) : |impInt f| ≤ impInt g :=
  abs_hasImpInt_le_of_le (hasImpInt_impInt hf) (hasImpInt_impInt hg) hfg

lemma impIntegrable_of_continuous_tail {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : Continuous f)
    (htail : ∀ x : ℝ, 1 ≤ |x| → |f x| ≤ M / x ^ 2) :
    ImpIntegrable f ∧ ∀ R : ℝ, 1 ≤ R → |impInt f - rInt (-R) R f| ≤ 2 * M / R :=
  impIntegrable_of_tail_inv_sq hM
    (fun _ _ hab => rIntegrable_of_continuousOn hab hf.continuousOn)
    (fun _ _ _ hac hcb => rInt_add_adjacent_of_continuousOn hac hcb hf.continuousOn)
    htail

lemma impInt_add_const_of_continuous_tail {f : ℝ → ℝ} {M : ℝ} (d : ℝ) (hM : 0 ≤ M) (hf : Continuous f)
    (htail : ∀ x : ℝ, 1 ≤ |x| → |f x| ≤ M / x ^ 2) :
    HasImpInt (fun x => f (x + d)) (impInt f) :=
  impInt_add_const_of_tail d hM
    (fun _ _ hab => rIntegrable_of_continuousOn hab hf.continuousOn)
    (fun _ _ _ hac hcb => rInt_add_adjacent_of_continuousOn hac hcb hf.continuousOn)
    htail

/-- The Cauchy normalization constant `C_π := ∫_{-∞}^∞ (1 + x^2)⁻¹ dx` (equals `π`, kept symbolic). -/
noncomputable def cauchyConst : ℝ := impInt (fun x => (1 + x ^ 2)⁻¹)

lemma hasImpInt_inv_one_add_sq : HasImpInt (fun x : ℝ => (1 + x ^ 2)⁻¹) cauchyConst := by
  have hc : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun x => by positivity
  have htail : ∀ x : ℝ, 1 ≤ |x| → |(1 + x ^ 2)⁻¹| ≤ 1 / x ^ 2 := fun x hx => by
    rw [abs_of_pos (by positivity), one_div]
    have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
    exact inv_anti₀ hx2 (by linarith)
  exact hasImpInt_impInt (impIntegrable_of_continuous_tail zero_le_one hc htail).1

lemma cauchyConst_pos : 0 < cauchyConst := by
  have hge : ∀ R : ℝ, 1 ≤ R → (1 / 2 : ℝ) ≤ rInt (-R) R (fun x => (1 + x ^ 2)⁻¹) := by
    intro R hR
    have hc : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun x => by positivity
    have h1 := rInt_add_adjacent_of_continuousOn (a := -R) (c := 0) (b := R) (by linarith) (by linarith) hc.continuousOn
    have h2 := rInt_add_adjacent_of_continuousOn (a := 0) (c := 1) (b := R) zero_le_one hR hc.continuousOn
    have hnn1 : 0 ≤ rInt (-R) 0 (fun x => (1 + x ^ 2)⁻¹) := by
      have h0 := hasRInt_const (0 : ℝ) (-R) 0
      simpa using hasRInt_mono (by linarith) h0
        (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith) hc.continuousOn)) (fun x _ => by positivity)
    have hnn2 : 0 ≤ rInt 1 R (fun x => (1 + x ^ 2)⁻¹) := by
      have h0 := hasRInt_const (0 : ℝ) 1 R
      simpa using hasRInt_mono hR h0
        (hasRInt_rInt (rIntegrable_of_continuousOn hR hc.continuousOn)) (fun x _ => by positivity)
    have h01 : (1 / 2 : ℝ) ≤ rInt 0 1 (fun x => (1 + x ^ 2)⁻¹) := by
      have h0 := hasRInt_const (1 / 2 : ℝ) 0 1
      have hmono := hasRInt_mono zero_le_one h0
        (hasRInt_rInt (rIntegrable_of_continuousOn zero_le_one hc.continuousOn))
        (fun x hx => by
          have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
          rw [one_div]; exact inv_anti₀ (by positivity) (by linarith))
      linarith
    linarith
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hasImpInt_inv_one_add_sq.2
    (eventually_ge_atTop (1 : ℝ) |>.mono hge)
  linarith

/-- Parametric continuity of improper integrals with a locally uniform `M / y^2` tail bound. -/
lemma continuous_impInt_param {H : ℝ × ℝ → ℝ} (hH : Continuous H)
    (htail : ∀ x₀ : ℝ, ∃ M ≥ 0, ∀ x ∈ Set.Icc (x₀ - 1) (x₀ + 1),
      ∀ y : ℝ, 1 ≤ |y| → |H (x, y)| ≤ M / y ^ 2) :
    Continuous (fun x => impInt (fun y => H (x, y))) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M, hM, hM_bd⟩ := htail x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set R : ℝ := max 1 (6 * M / ε + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_err : 2 * M / R < ε / 3 := by
    have hRpos : 0 < R := by linarith
    have hR_big : 6 * M / ε < R := lt_of_lt_of_le (by linarith) (le_max_right 1 _)
    have hmul : 6 * M < R * ε := (div_lt_iff₀ hε).mp hR_big
    rw [div_lt_iff₀ hRpos]; linarith
  have hcont_rInt : ContinuousOn (fun x => rInt (-R) R (fun y => H (x, y))) (Set.Icc (x₀ - 1) (x₀ + 1)) :=
    continuousOn_rInt_param (by linarith) (by linarith) hH.continuousOn
  have hca : ContinuousAt (fun x => rInt (-R) R (fun y => H (x, y))) x₀ :=
    hcont_rInt.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  rw [Metric.continuousAt_iff] at hca
  obtain ⟨δ, hδ, hδ_prop⟩ := hca (ε / 3) (by positivity)
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have hx_mem : x ∈ Set.Icc (x₀ - 1) (x₀ + 1) := by
    have h1 : |x - x₀| < 1 := hx.trans_le (min_le_left _ _)
    rw [abs_lt] at h1; exact ⟨by linarith, by linarith⟩
  have hx0_mem : x₀ ∈ Set.Icc (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
  have hx_slice : Continuous (fun y => H (x, y)) := hH.comp (continuous_const.prodMk continuous_id)
  have hx0_slice : Continuous (fun y => H (x₀, y)) := hH.comp (continuous_const.prodMk continuous_id)
  have herr_x := (impIntegrable_of_continuous_tail hM hx_slice (hM_bd x hx_mem)).2 R hR1
  have herr_x0 := (impIntegrable_of_continuous_tail hM hx0_slice (hM_bd x₀ hx0_mem)).2 R hR1
  have hmid : |rInt (-R) R (fun y => H (x, y)) - rInt (-R) R (fun y => H (x₀, y))| < ε / 3 := by
    simpa [Real.dist_eq] using hδ_prop (hx.trans_le (min_le_right _ _))
  have htri : |impInt (fun y => H (x, y)) - impInt (fun y => H (x₀, y))| ≤
      |impInt (fun y => H (x, y)) - rInt (-R) R (fun y => H (x, y))| +
      |rInt (-R) R (fun y => H (x, y)) - rInt (-R) R (fun y => H (x₀, y))| +
      |impInt (fun y => H (x₀, y)) - rInt (-R) R (fun y => H (x₀, y))| := by
    have hrew : impInt (fun y => H (x, y)) - impInt (fun y => H (x₀, y)) =
        (impInt (fun y => H (x, y)) - rInt (-R) R (fun y => H (x, y))) +
        (rInt (-R) R (fun y => H (x, y)) - rInt (-R) R (fun y => H (x₀, y))) +
        -(impInt (fun y => H (x₀, y)) - rInt (-R) R (fun y => H (x₀, y))) := by ring
    rw [hrew]
    have h1 := abs_add_le
      ((impInt (fun y => H (x, y)) - rInt (-R) R (fun y => H (x, y))) +
       (rInt (-R) R (fun y => H (x, y)) - rInt (-R) R (fun y => H (x₀, y))))
      (-(impInt (fun y => H (x₀, y)) - rInt (-R) R (fun y => H (x₀, y))))
    have h2 := abs_add_le
      (impInt (fun y => H (x, y)) - rInt (-R) R (fun y => H (x, y)))
      (rInt (-R) R (fun y => H (x, y)) - rInt (-R) R (fun y => H (x₀, y)))
    rw [abs_neg] at h1; linarith
  linarith

private lemma impIntegrable_slice_of_sep_tail {G : ℝ × ℝ → ℝ} (hG : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hGbd : ∀ x y : ℝ, |G (x, y)| ≤ M / ((1 + x ^ 2) * (1 + y ^ 2))) :
    Continuous (fun x => impInt (fun y => G (x, y))) ∧
    ImpIntegrable (fun x => impInt (fun y => G (x, y))) ∧
    (∀ x : ℝ, |impInt (fun y => G (x, y))| ≤ M * cauchyConst / (1 + x ^ 2)) := by
  have hinner_cont : Continuous (fun x => impInt (fun y => G (x, y))) := by
    refine continuous_impInt_param hG fun _ => ⟨M, hM, fun x _ y hy => ?_⟩
    have hy2 : 0 < y ^ 2 := by rw [← sq_abs]; positivity
    exact (hGbd x y).trans (div_le_div_of_nonneg_left hM hy2 (by nlinarith [sq_nonneg x]))
  have hinner_bd : ∀ x : ℝ, |impInt (fun y => G (x, y))| ≤ M * cauchyConst / (1 + x ^ 2) := by
    intro x
    have hx_cont : Continuous (fun y => G (x, y)) := hG.comp (continuous_const.prodMk continuous_id)
    have hslice_imp : ImpIntegrable (fun y => G (x, y)) :=
      (impIntegrable_of_continuous_tail hM hx_cont fun y hy => by
        have hy2 : 0 < y ^ 2 := by rw [← sq_abs]; positivity
        exact (hGbd x y).trans (div_le_div_of_nonneg_left hM hy2 (by nlinarith [sq_nonneg x]))).1
    have hdom : HasImpInt (fun y => (M / (1 + x ^ 2)) * (1 + y ^ 2)⁻¹) ((M / (1 + x ^ 2)) * cauchyConst) :=
      hasImpInt_const_mul (M / (1 + x ^ 2)) hasImpInt_inv_one_add_sq
    have hle := abs_hasImpInt_le_of_le (hasImpInt_impInt hslice_imp) hdom fun y => by
      have hrew : M / ((1 + x ^ 2) * (1 + y ^ 2)) = (M / (1 + x ^ 2)) * (1 + y ^ 2)⁻¹ := by
        rw [div_mul_eq_div_div, div_eq_mul_inv]
      rw [← hrew]; exact hGbd x y
    have hrew2 : M / (1 + x ^ 2) * cauchyConst = M * cauchyConst / (1 + x ^ 2) := by ring
    rwa [hrew2] at hle
  have houter_imp : ImpIntegrable (fun x => impInt (fun y => G (x, y))) := by
    refine (impIntegrable_of_continuous_tail (mul_nonneg hM cauchyConst_pos.le) hinner_cont fun x hx => ?_).1
    have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
    exact (hinner_bd x).trans (div_le_div_of_nonneg_left (mul_nonneg hM cauchyConst_pos.le) hx2 (by linarith))
  exact ⟨hinner_cont, houter_imp, hinner_bd⟩

/-- 2D Improper Fubini theorem for continuous kernels dominated by `M / ((1 + x^2)(1 + y^2))`. -/
theorem impInt_swap_of_sep_tail {K : ℝ × ℝ → ℝ} (hK : Continuous K) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ x y : ℝ, |K (x, y)| ≤ M / ((1 + x ^ 2) * (1 + y ^ 2))) :
    impInt (fun x => impInt (fun y => K (x, y))) =
      impInt (fun y => impInt (fun x => K (x, y))) := by
  have happrox : ∀ (G : ℝ × ℝ → ℝ), Continuous G →
      (∀ x y : ℝ, |G (x, y)| ≤ M / ((1 + x ^ 2) * (1 + y ^ 2))) →
      ∀ R : ℝ, 1 ≤ R →
        |impInt (fun x => impInt (fun y => G (x, y))) -
          rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y)))| ≤
        4 * M * cauchyConst / R := by
    intro G hG hGbd R hR
    obtain ⟨hinner_cont, _, hinner_bd⟩ := impIntegrable_slice_of_sep_tail hG hM hGbd
    have houter_tail : ∀ x : ℝ, 1 ≤ |x| → |impInt (fun y => G (x, y))| ≤ (M * cauchyConst) / x ^ 2 := by
      intro x hx
      have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
      exact (hinner_bd x).trans (div_le_div_of_nonneg_left (mul_nonneg hM cauchyConst_pos.le) hx2 (by linarith))
    have herr1 : |impInt (fun x => impInt (fun y => G (x, y))) -
        rInt (-R) R (fun x => impInt (fun y => G (x, y)))| ≤ 2 * (M * cauchyConst) / R :=
      (impIntegrable_of_continuous_tail (mul_nonneg hM cauchyConst_pos.le) hinner_cont houter_tail).2 R hR
    have hrInt_y_cont : ContinuousOn (fun x => rInt (-R) R (fun y => G (x, y))) (Set.Icc (-R) R) :=
      continuousOn_rInt_param (by linarith) (by linarith) hG.continuousOn
    have h1 := hasRInt_rInt (rIntegrable_of_continuousOn (a := -R) (b := R) (by linarith) hinner_cont.continuousOn)
    have h2 := hasRInt_rInt (rIntegrable_of_continuousOn (a := -R) (b := R) (by linarith) hrInt_y_cont)
    have hdom_x : HasRInt (fun x => (2 * M / R) * (1 + x ^ 2)⁻¹) (-R) R
        ((2 * M / R) * rInt (-R) R (fun x => (1 + x ^ 2)⁻¹)) :=
      hasRInt_const_mul (2 * M / R) (hasRInt_rInt (hasImpInt_inv_one_add_sq.1 R (by linarith)))
    have hpt_err : ∀ x ∈ Set.Icc (-R) R,
        |impInt (fun y => G (x, y)) - rInt (-R) R (fun y => G (x, y))| ≤
          (2 * M / R) * (1 + x ^ 2)⁻¹ := by
      intro x _
      have hx_cont : Continuous (fun y => G (x, y)) := hG.comp (continuous_const.prodMk continuous_id)
      have hMx : 0 ≤ M / (1 + x ^ 2) := by positivity
      have hstail : ∀ y : ℝ, 1 ≤ |y| → |G (x, y)| ≤ (M / (1 + x ^ 2)) / y ^ 2 := fun y hy => by
        have h1 := hGbd x y
        have hy2 : 0 < y ^ 2 := by rw [← sq_abs]; positivity
        have hrew : (M / (1 + x ^ 2)) / y ^ 2 = M / ((1 + x ^ 2) * y ^ 2) := by rw [div_div]
        rw [hrew]
        exact h1.trans (div_le_div_of_nonneg_left hM (by positivity) (by nlinarith [sq_nonneg x]))
      have hres := (impIntegrable_of_continuous_tail hMx hx_cont hstail).2 R hR
      have hrew : 2 * (M / (1 + x ^ 2)) / R = (2 * M / R) * (1 + x ^ 2)⁻¹ := by ring
      rwa [hrew] at hres
    have herr2_raw := abs_hasRInt_le_of_le (a := -R) (b := R) (by linarith) (hasRInt_sub h1 h2) hdom_x hpt_err
    have hc_le : rInt (-R) R (fun x => (1 + x ^ 2)⁻¹) ≤ cauchyConst := by
      have hmono_R : ∀ R₂ : ℝ, R ≤ R₂ →
          rInt (-R) R (fun x => (1 + x ^ 2)⁻¹) ≤ rInt (-R₂) R₂ (fun x => (1 + x ^ 2)⁻¹) := by
        intro R₂ hR₂
        have hc_inv : Continuous (fun x : ℝ => (1 + x ^ 2)⁻¹) :=
          (continuous_const.add (continuous_pow 2)).inv₀ fun x => by positivity
        have ha1 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := -R) (b := R) (by linarith) (by linarith) hc_inv.continuousOn
        have ha2 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := R) (b := R₂) (by linarith) hR₂ hc_inv.continuousOn
        have hnn1 : 0 ≤ rInt (-R₂) (-R) (fun x => (1 + x ^ 2)⁻¹) := by
          simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R₂) (-R))
            (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith) hc_inv.continuousOn)) (fun _ _ => by positivity)
        have hnn2 : 0 ≤ rInt R R₂ (fun x => (1 + x ^ 2)⁻¹) := by
          simpa using hasRInt_mono hR₂ (hasRInt_const 0 R R₂)
            (hasRInt_rInt (rIntegrable_of_continuousOn hR₂ hc_inv.continuousOn)) (fun _ _ => by positivity)
        linarith
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hasImpInt_inv_one_add_sq.2
        ((eventually_ge_atTop R).mono hmono_R)
    have herr2 : |rInt (-R) R (fun x => impInt (fun y => G (x, y))) -
        rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y)))| ≤ 2 * M * cauchyConst / R := by
      have hmul : (2 * M / R) * rInt (-R) R (fun x => (1 + x ^ 2)⁻¹) ≤ (2 * M / R) * cauchyConst :=
        mul_le_mul_of_nonneg_left hc_le (by positivity)
      have hrew : (2 * M / R) * cauchyConst = 2 * M * cauchyConst / R := by ring
      linarith
    have htri : |impInt (fun x => impInt (fun y => G (x, y))) -
        rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y)))| ≤
        |impInt (fun x => impInt (fun y => G (x, y))) - rInt (-R) R (fun x => impInt (fun y => G (x, y)))| +
        |rInt (-R) R (fun x => impInt (fun y => G (x, y))) -
          rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y)))| := by
      have hsp : impInt (fun x => impInt (fun y => G (x, y))) -
          rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y))) =
          (impInt (fun x => impInt (fun y => G (x, y))) - rInt (-R) R (fun x => impInt (fun y => G (x, y)))) +
          (rInt (-R) R (fun x => impInt (fun y => G (x, y))) -
            rInt (-R) R (fun x => rInt (-R) R (fun y => G (x, y)))) := by ring
      rw [hsp]; exact abs_add_le _ _
    have hadd_eq : 2 * (M * cauchyConst) / R + 2 * M * cauchyConst / R = 4 * M * cauchyConst / R := by ring
    linarith
  have hKswap : Continuous (fun p : ℝ × ℝ => K (p.2, p.1)) := hK.comp continuous_swap
  have hKswap_bd : ∀ y x : ℝ, |K (x, y)| ≤ M / ((1 + y ^ 2) * (1 + x ^ 2)) := fun y x => by
    rw [mul_comm (1 + y ^ 2)]; exact hbd x y
  have hdiff_le : ∀ R : ℝ, 1 ≤ R →
      |impInt (fun x => impInt (fun y => K (x, y))) -
        impInt (fun y => impInt (fun x => K (x, y)))| ≤ 8 * M * cauchyConst / R := by
    intro R hR
    have h1 := happrox K hK hbd R hR
    have h2 := happrox (fun p : ℝ × ℝ => K (p.2, p.1)) hKswap hKswap_bd R hR
    dsimp only at h2
    have hrect : rInt (-R) R (fun x => rInt (-R) R (fun y => K (x, y))) =
        rInt (-R) R (fun y => rInt (-R) R (fun x => K (x, y))) :=
      rInt_swap_of_continuousOn (by linarith) (by linarith) hK.continuousOn
    rw [← hrect] at h2
    have h2' : |impInt (fun y => impInt (fun x => K (x, y))) -
        rInt (-R) R (fun x => rInt (-R) R (fun y => K (x, y)))| ≤ 4 * M * cauchyConst / R := h2
    have htri := abs_sub_le
      (impInt (fun x => impInt (fun y => K (x, y))))
      (rInt (-R) R (fun x => rInt (-R) R (fun y => K (x, y))))
      (impInt (fun y => impInt (fun x => K (x, y))))
    rw [abs_sub_comm (rInt (-R) R (fun x => rInt (-R) R (fun y => K (x, y))))] at htri
    have hsum_err : 4 * M * cauchyConst / R + 4 * M * cauchyConst / R = 8 * M * cauchyConst / R := by ring
    linarith [h1, h2', htri, hsum_err]
  have hzero : |impInt (fun x => impInt (fun y => K (x, y))) -
      impInt (fun y => impInt (fun x => K (x, y)))| ≤ 0 := by
    have hlim : Tendsto (fun R : ℝ => 8 * M * cauchyConst / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (8 * M * cauchyConst)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim ((eventually_ge_atTop (1 : ℝ)).mono hdiff_le)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-! ### 5.2 Standard 1D Gaussian Kernel, Normalization `gaussZ`, and Moments -/

noncomputable def gaussPdf (x : ℝ) : ℝ := rexp (-(x ^ 2) / 2)

lemma gaussPdf_pos (x : ℝ) : 0 < gaussPdf x := rexp_pos _

lemma gaussPdf_nonneg (x : ℝ) : 0 ≤ gaussPdf x := (gaussPdf_pos x).le

lemma gaussPdf_le_one (x : ℝ) : gaussPdf x ≤ 1 := by
  unfold gaussPdf
  rw [← rexp_zero]
  exact rexp_mono (by nlinarith [sq_nonneg x])

lemma gaussPdf_neg (x : ℝ) : gaussPdf (-x) = gaussPdf x := by
  unfold gaussPdf; congr 1; ring

lemma continuous_gaussPdf : Continuous gaussPdf :=
  continuous_rexp.comp (((continuous_pow 2).neg).div_const 2)

lemma hasDerivAt_gaussPdf (x : ℝ) : HasDerivAt gaussPdf (-x * gaussPdf x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hneg := hasDerivAt_const_mul_real (-(1 / 2 : ℝ)) hp
    have hfn : (fun t : ℝ => -(1 / 2 : ℝ) * t ^ 2) = fun t => -(t ^ 2) / 2 := by ext t; ring
    rw [hfn] at hneg
    convert hneg using 1; ring
  have hc := (hasDerivAt_rexp (-(x ^ 2) / 2)).comp x h1
  convert hc using 1; unfold gaussPdf; ring

lemma rexp_ge_one_add_sq {u : ℝ} (hu : 0 ≤ u) : 1 + u + u ^ 2 / 2 ≤ rexp u := by
  unfold rexp
  have h := (summable_exp_term u).sum_le_tsum (Finset.range 3) (fun n _ => by positivity)
  have hsum : ∑ i ∈ Finset.range 3, u ^ i / (i.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  linarith

/-- Uniform polynomial-times-Gaussian decay bound for any `α > 0`. -/
lemma exp_neg_alpha_sq_poly_bound {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∃ C > 0, ∀ x : ℝ, (1 + |x| ^ m) * (1 + x ^ 2) * rexp (-(α * x ^ 2)) ≤ C := by
  set k : ℕ := m + 1
  set C : ℝ := max 4 (4 * (k.factorial : ℝ) / α ^ k)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x => ?_⟩
  by_cases hx : |x| ≤ 1
  · have h1 : 1 + |x| ^ m ≤ 2 := by linarith [pow_le_one₀ (abs_nonneg x) hx (n := m)]
    have h2 : 1 + x ^ 2 ≤ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    have h3 : rexp (-(α * x ^ 2)) ≤ 1 := by
      rw [← rexp_zero]; exact rexp_mono (by nlinarith [sq_nonneg x])
    have h4 : (1 + |x| ^ m) * (1 + x ^ 2) ≤ 4 := by nlinarith
    have h5 : (1 + |x| ^ m) * (1 + x ^ 2) * rexp (-(α * x ^ 2)) ≤ 4 := by
      nlinarith [rexp_pos (-(α * x ^ 2))]
    exact h5.trans (le_max_left _ _)
  · push_neg at hx
    have hx1 : 1 ≤ |x| := hx.le
    have hxm : 1 ≤ |x| ^ m := one_le_pow₀ hx1
    have hx2 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    have h1 : 1 + |x| ^ m ≤ 2 * |x| ^ m := by linarith
    have h2 : 1 + x ^ 2 ≤ 2 * x ^ 2 := by linarith
    have hpow_le : |x| ^ m * x ^ 2 ≤ (x ^ 2) ^ k := by
      have hsq : |x| ^ m ≤ |x| ^ (2 * m) := pow_le_pow_right₀ hx1 (by omega)
      have heq : |x| ^ (2 * m) = (x ^ 2) ^ m := by rw [pow_mul, sq_abs]
      have hk : (x ^ 2) ^ k = (x ^ 2) ^ m * x ^ 2 := by dsimp only [k]; rw [pow_succ]
      rw [hk]; rw [heq] at hsq
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg x)
    have hpoly : (1 + |x| ^ m) * (1 + x ^ 2) ≤ 4 * (x ^ 2) ^ k := by
      have hprod : (1 + |x| ^ m) * (1 + x ^ 2) ≤ (2 * |x| ^ m) * (2 * x ^ 2) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have hexp := rexp_ge_pow_div_fact (show 0 ≤ α * x ^ 2 by positivity) k
    have hexp_inv : rexp (-(α * x ^ 2)) ≤ (k.factorial : ℝ) / (α * x ^ 2) ^ k := by
      rw [rexp_neg]
      have hlhs : 0 < (α * x ^ 2) ^ k / (k.factorial : ℝ) := by positivity
      have hinv := inv_anti₀ hlhs hexp
      rwa [inv_div] at hinv
    have hbound : (1 + |x| ^ m) * (1 + x ^ 2) * rexp (-(α * x ^ 2)) ≤ 4 * (k.factorial : ℝ) / α ^ k := by
      calc (1 + |x| ^ m) * (1 + x ^ 2) * rexp (-(α * x ^ 2))
          ≤ (4 * (x ^ 2) ^ k) * ((k.factorial : ℝ) / (α * x ^ 2) ^ k) :=
            mul_le_mul hpoly hexp_inv (rexp_pos _).le (by positivity)
        _ = 4 * (k.factorial : ℝ) / α ^ k := by
            rw [mul_pow]
            have hx2k : (x ^ 2) ^ k ≠ 0 := by positivity
            have hαk : α ^ k ≠ 0 := by positivity
            field_simp [hx2k, hαk]
    exact hbound.trans (le_max_right _ _)

lemma gaussPdf_poly_tail (m : ℕ) :
    ∃ C > 0, ∀ x : ℝ, (1 + |x| ^ m) * gaussPdf x ≤ C / (1 + x ^ 2) := by
  obtain ⟨C, hC, hbd⟩ := exp_neg_alpha_sq_poly_bound (show (0 : ℝ) < 1 / 2 by norm_num) m
  refine ⟨C, hC, fun x => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hrew : gaussPdf x = rexp (-(1 / 2 * x ^ 2)) := by unfold gaussPdf; congr 1; ring
  rw [hrew]
  have := hbd x
  linarith

lemma impIntegrable_poly_gaussPdf {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x : ℝ, |f x| ≤ C * (1 + |x| ^ m)) :
    ImpIntegrable (fun x => f x * gaussPdf x) := by
  obtain ⟨K, hK, hKbd⟩ := gaussPdf_poly_tail m
  refine (impIntegrable_of_continuous_tail (mul_nonneg hC hK.le) (hf.mul continuous_gaussPdf) ?_).1
  intro x hx
  rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
  have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
  calc |f x| * gaussPdf x ≤ C * (1 + |x| ^ m) * gaussPdf x :=
        mul_le_mul_of_nonneg_right (hbd x) (gaussPdf_nonneg x)
    _ = C * ((1 + |x| ^ m) * gaussPdf x) := by ring
    _ ≤ C * (K / (1 + x ^ 2)) := mul_le_mul_of_nonneg_left (hKbd x) hC
    _ = (C * K) / (1 + x ^ 2) := by ring
    _ ≤ (C * K) / x ^ 2 := div_le_div_of_nonneg_left (mul_nonneg hC hK.le) hx2 (by linarith)

lemma tendsto_pow_mul_gaussPdf_atTop (m : ℕ) :
    Tendsto (fun R : ℝ => R ^ m * gaussPdf R) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := gaussPdf_poly_tail m
  refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR => by positivity [gaussPdf_nonneg R])
    (eventually_ge_atTop (1 : ℝ) |>.mono fun R hR => ?_)
    (by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul C)
  have hR_pos : 0 < R := by linarith
  have h1 := hbd R
  rw [abs_of_pos hR_pos] at h1
  have h2 : R ^ m * gaussPdf R ≤ (1 + R ^ m) * gaussPdf R := by
    nlinarith [gaussPdf_pos R]
  have h3 : C / (1 + R ^ 2) ≤ C / R := by
    apply div_le_div_of_nonneg_left hC.le hR_pos
    nlinarith
  calc R ^ m * gaussPdf R ≤ (1 + R ^ m) * gaussPdf R := h2
    _ ≤ C / (1 + R ^ 2) := h1
    _ ≤ C / R := h3
    _ = C * R⁻¹ := div_eq_mul_inv C R

/-- Normalization constant `Z_G := ∫_{-∞}^∞ exp(-x^2/2) dx` (equals `√(2π)`). -/
noncomputable def gaussZ : ℝ := impInt gaussPdf

lemma hasImpInt_gaussPdf : HasImpInt gaussPdf gaussZ := by
  have h := impIntegrable_poly_gaussPdf (f := fun _ => 1) continuous_const (C := 1) (m := 0) zero_le_one
    (fun _ => by norm_num)
  have heq : (fun x => (1 : ℝ) * gaussPdf x) = gaussPdf := by ext x; ring
  rw [heq] at h
  exact hasImpInt_impInt h

lemma gaussZ_pos : 0 < gaussZ := by
  have hge : ∀ R : ℝ, 1 ≤ R → rexp (-(1 / 2 : ℝ)) ≤ rInt (-R) R gaussPdf := by
    intro R hR
    have h1 := rInt_add_adjacent_of_continuousOn (a := -R) (c := 0) (b := R) (by linarith) (by linarith)
      continuous_gaussPdf.continuousOn
    have h2 := rInt_add_adjacent_of_continuousOn (a := 0) (c := 1) (b := R) zero_le_one hR
      continuous_gaussPdf.continuousOn
    have hnn1 : 0 ≤ rInt (-R) 0 gaussPdf := by
      simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R) 0)
        (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith) continuous_gaussPdf.continuousOn))
        (fun x _ => gaussPdf_nonneg x)
    have hnn2 : 0 ≤ rInt 1 R gaussPdf := by
      simpa using hasRInt_mono hR (hasRInt_const 0 1 R)
        (hasRInt_rInt (rIntegrable_of_continuousOn hR continuous_gaussPdf.continuousOn))
        (fun x _ => gaussPdf_nonneg x)
    have h01 : rexp (-(1 / 2 : ℝ)) ≤ rInt 0 1 gaussPdf := by
      have hmono := hasRInt_mono zero_le_one (hasRInt_const (rexp (-(1 / 2 : ℝ))) 0 1)
        (hasRInt_rInt (rIntegrable_of_continuousOn zero_le_one continuous_gaussPdf.continuousOn))
        (fun x hx => by
          unfold gaussPdf; exact rexp_mono (by nlinarith [hx.1, hx.2]))
      linarith
    linarith
  have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hasImpInt_gaussPdf.2
    ((eventually_ge_atTop (1 : ℝ)).mono hge)
  linarith [rexp_pos (-(1 / 2 : ℝ))]

/-- Upper bound `gaussZ ≤ 1953 / 740 < √7` via `[0, 1]` quadratic Taylor bound + `[1, ∞)` tangent bound. -/
lemma gaussZ_le : gaussZ ≤ 1953 / 740 := by
  have hbound : ∀ R : ℝ, 1 ≤ R → rInt (-R) R gaussPdf ≤ 1953 / 740 := by
    intro R hR
    have hsplit0 := rInt_add_adjacent_of_continuousOn (a := -R) (c := 0) (b := R) (by linarith) (by linarith)
      continuous_gaussPdf.continuousOn
    have heven : rInt (-R) 0 gaussPdf = rInt 0 R gaussPdf := by
      have h1 := hasRInt_neg_arg (a := -R) (b := 0)
        (by simpa using hasRInt_rInt (rIntegrable_of_continuousOn (by linarith) continuous_gaussPdf.continuousOn))
      have h2 : (fun x => gaussPdf (-x)) = gaussPdf := funext gaussPdf_neg
      rw [h2] at h1
      exact rInt_eq_of_hasRInt h1
    have hsplit1 := rInt_add_adjacent_of_continuousOn (a := 0) (c := 1) (b := R) zero_le_one hR
      continuous_gaussPdf.continuousOn
    -- Bound on [0, 1]: exp(-x^2/2) ≤ 1 - x^2/2 + x^4/8, integral = 103/120
    have h01 : rInt 0 1 gaussPdf ≤ 103 / 120 := by
      let F₁ : ℝ → ℝ := fun x => x - x ^ 3 / 6 + x ^ 5 / 40
      let f₁ : ℝ → ℝ := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 8
      have hF₁d : ∀ x : ℝ, HasDerivAt F₁ (f₁ x) x := fun x => by
        have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
        have h3 : HasDerivAt (fun t : ℝ => (1 / 6 : ℝ) * t ^ 3) ((1 / 6 : ℝ) * (3 * x ^ 2)) x := by
          simpa using hasDerivAt_const_mul_real (1 / 6 : ℝ) (hasDerivAt_pow 3 x)
        have h5 : HasDerivAt (fun t : ℝ => (1 / 40 : ℝ) * t ^ 5) ((1 / 40 : ℝ) * (5 * x ^ 4)) x := by
          simpa using hasDerivAt_const_mul_real (1 / 40 : ℝ) (hasDerivAt_pow 5 x)
        have hcomb := hasDerivAt_add_real (hasDerivAt_sub_real h1 h3) h5
        convert hcomb using 1
        · ext t; dsimp only [F₁]; ring
        · dsimp only [f₁]; ring
      have hF₁c : Continuous F₁ :=
        (continuous_id.sub ((continuous_pow 3).div_const 6)).add ((continuous_pow 5).div_const 40)
      have hf₁c : Continuous f₁ :=
        (continuous_const.sub ((continuous_pow 2).div_const 2)).add ((continuous_pow 4).div_const 8)
      have hr1 := hasRInt_of_hasDerivAt zero_le_one hf₁c.continuousOn hF₁c.continuousOn (fun x _ => hF₁d x)
      have hle := hasRInt_mono zero_le_one
        (hasRInt_rInt (rIntegrable_of_continuousOn zero_le_one continuous_gaussPdf.continuousOn)) hr1
        (fun x hx => by
          have hu0 : 0 ≤ x ^ 2 / 2 := by positivity
          have hu1 : x ^ 2 / 2 ≤ 1 := by nlinarith [hx.1, hx.2]
          have hq := rexp_neg_le_quad hu0 hu1
          have hrew : -(x ^ 2 / 2) = -(x ^ 2) / 2 := by ring
          rw [hrew] at hq
          dsimp only [gaussPdf, f₁]; linarith)
      have hval : F₁ 1 - F₁ 0 = 103 / 120 := by dsimp only [F₁]; norm_num
      rwa [hval] at hle
    -- Bound on [1, R]: exp(-x^2/2) ≤ exp(9/8 - 3x/2), integral ≤ (2/3) * exp(-3/8) ≤ 256/555
    have h1R : rInt 1 R gaussPdf ≤ 256 / 555 := by
      let F₂ : ℝ → ℝ := fun x => -(2 / 3 : ℝ) * rexp (9 / 8 - 3 * x / 2)
      let f₂ : ℝ → ℝ := fun x => rexp (9 / 8 - 3 * x / 2)
      have hF₂d : ∀ x : ℝ, HasDerivAt F₂ (f₂ x) x := fun x => by
        have hlin : HasDerivAt (fun t : ℝ => (9 / 8 : ℝ) - (3 / 2 : ℝ) * t) (-(3 / 2 : ℝ)) x := by
          have h1 := hasDerivAt_const x (9 / 8 : ℝ)
          have h2 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * t) (3 / 2 : ℝ) x := by
            simpa [mul_one] using hasDerivAt_const_mul_real (3 / 2 : ℝ) (hasDerivAt_id x)
          simpa using hasDerivAt_sub_real h1 h2
        have hlin' : HasDerivAt (fun t : ℝ => 9 / 8 - 3 * t / 2) (-(3 / 2 : ℝ)) x := by
          convert hlin using 1; ext t; ring
        have hcomp := (hasDerivAt_rexp (9 / 8 - 3 * x / 2)).comp x hlin'
        have hmul := hasDerivAt_const_mul_real (-(2 / 3 : ℝ)) hcomp
        convert hmul using 1
        dsimp only [f₂]; ring
      have hf₂c : Continuous f₂ :=
        continuous_rexp.comp (continuous_const.sub ((continuous_const.mul continuous_id).div_const 2))
      have hF₂c : Continuous F₂ := continuous_const.mul hf₂c
      have hr2 := hasRInt_of_hasDerivAt hR hf₂c.continuousOn hF₂c.continuousOn (fun x _ => hF₂d x)
      have hle := hasRInt_mono hR
        (hasRInt_rInt (rIntegrable_of_continuousOn hR continuous_gaussPdf.continuousOn)) hr2
        (fun x _ => by
          dsimp only [gaussPdf, f₂]
          exact rexp_mono (by nlinarith [sq_nonneg (x - 3 / 2)]))
      have hrexp_bd : rexp (-(3 / 8 : ℝ)) ≤ 128 / 185 := by
        have hge := rexp_ge_one_add_sq (show (0 : ℝ) ≤ 3 / 8 by norm_num)
        have hge' : (185 / 128 : ℝ) ≤ rexp (3 / 8) := by norm_num at hge ⊢; linarith
        rw [rexp_neg]
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 185 / 128) hge'
        norm_num at hinv ⊢; linarith
      have hF₂R : F₂ R ≤ 0 := by
        dsimp only [F₂]; linarith [rexp_pos (9 / 8 - 3 * R / 2)]
      have hF₂1 : -F₂ 1 = (2 / 3 : ℝ) * rexp (-(3 / 8 : ℝ)) := by
        dsimp only [F₂]; ring_nf
      linarith
    linarith
  exact le_of_tendsto hasImpInt_gaussPdf.2 ((eventually_ge_atTop (1 : ℝ)).mono hbound)

lemma gaussZ_sq_lt_seven : gaussZ ^ 2 < 7 := by
  have h1 : 0 < gaussZ := gaussZ_pos
  have h2 : gaussZ ≤ 1953 / 740 := gaussZ_le
  nlinarith

/-- Standard 1D Gaussian expectation `E[f(Z)] = Z_G⁻¹ ∫ f(x) exp(-x^2/2) dx`. -/
noncomputable def gaussExpect1D (f : ℝ → ℝ) : ℝ :=
  gaussZ⁻¹ * impInt (fun x => f x * gaussPdf x)

lemma gaussExpect1D_congr {f g : ℝ → ℝ} (hfg : ∀ x, f x = g x) :
    gaussExpect1D f = gaussExpect1D g := by
  unfold gaussExpect1D; congr 1; congr 1; ext x; rw [hfg x]

lemma gaussExpect1D_const (c : ℝ) : gaussExpect1D (fun _ => c) = c := by
  unfold gaussExpect1D
  rw [impInt_const_mul c ⟨gaussZ, hasImpInt_gaussPdf⟩, impInt_eq_of_hasImpInt hasImpInt_gaussPdf]
  field_simp [gaussZ_pos.ne']

lemma gaussExpect1D_one : gaussExpect1D (fun _ => 1) = 1 := gaussExpect1D_const 1

lemma gaussExpect1D_add {f g : ℝ → ℝ}
    (hf : ImpIntegrable (fun x => f x * gaussPdf x))
    (hg : ImpIntegrable (fun x => g x * gaussPdf x)) :
    gaussExpect1D (fun x => f x + g x) = gaussExpect1D f + gaussExpect1D g := by
  unfold gaussExpect1D
  have heq : (fun x => (f x + g x) * gaussPdf x) = fun x => f x * gaussPdf x + g x * gaussPdf x := by
    ext x; ring
  rw [heq, impInt_add hf hg, mul_add]

lemma gaussExpect1D_sub {f g : ℝ → ℝ}
    (hf : ImpIntegrable (fun x => f x * gaussPdf x))
    (hg : ImpIntegrable (fun x => g x * gaussPdf x)) :
    gaussExpect1D (fun x => f x - g x) = gaussExpect1D f - gaussExpect1D g := by
  unfold gaussExpect1D
  have heq : (fun x => (f x - g x) * gaussPdf x) = fun x => f x * gaussPdf x - g x * gaussPdf x := by
    ext x; ring
  rw [heq, impInt_sub hf hg, mul_sub]

lemma gaussExpect1D_const_mul (c : ℝ) {f : ℝ → ℝ}
    (hf : ImpIntegrable (fun x => f x * gaussPdf x)) :
    gaussExpect1D (fun x => c * f x) = c * gaussExpect1D f := by
  unfold gaussExpect1D
  have heq : (fun x => (c * f x) * gaussPdf x) = fun x => c * (f x * gaussPdf x) := by ext x; ring
  rw [heq, impInt_const_mul c hf]; ring

lemma gaussExpect1D_mono {f g : ℝ → ℝ}
    (hf : ImpIntegrable (fun x => f x * gaussPdf x))
    (hg : ImpIntegrable (fun x => g x * gaussPdf x))
    (hfg : ∀ x, f x ≤ g x) : gaussExpect1D f ≤ gaussExpect1D g := by
  unfold gaussExpect1D
  exact mul_le_mul_of_nonneg_left
    (impInt_mono hf hg fun x => mul_le_mul_of_nonneg_right (hfg x) (gaussPdf_nonneg x))
    (by positivity [gaussZ_pos])

lemma abs_gaussExpect1D_le {f g : ℝ → ℝ}
    (hf : ImpIntegrable (fun x => f x * gaussPdf x))
    (hg : ImpIntegrable (fun x => g x * gaussPdf x))
    (hfg : ∀ x, |f x| ≤ g x) : |gaussExpect1D f| ≤ gaussExpect1D g := by
  unfold gaussExpect1D
  rw [abs_mul, abs_of_pos (inv_pos.mpr gaussZ_pos)]
  exact mul_le_mul_of_nonneg_left
    (abs_impInt_le hf hg fun x => by
      rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
      exact mul_le_mul_of_nonneg_right (hfg x) (gaussPdf_nonneg x))
    (by positivity [gaussZ_pos])

lemma gaussExpect1D_neg_arg {f : ℝ → ℝ} (hf : ImpIntegrable (fun x => f x * gaussPdf x)) :
    gaussExpect1D (fun x => f (-x)) = gaussExpect1D f := by
  unfold gaussExpect1D; congr 1
  have h1 := hasImpInt_neg_arg (hasImpInt_impInt hf)
  have heq : (fun x => f (-x) * gaussPdf (-x)) = fun x => f (-x) * gaussPdf x := by
    ext x; rw [gaussPdf_neg]
  rw [heq] at h1
  exact impInt_eq_of_hasImpInt h1

lemma gaussExpect1D_odd_eq_zero {f : ℝ → ℝ} (hf : ImpIntegrable (fun x => f x * gaussPdf x))
    (hodd : ∀ x, f (-x) = -f x) : gaussExpect1D f = 0 := by
  have h1 := gaussExpect1D_neg_arg hf
  have h2 : gaussExpect1D (fun x => f (-x)) = -gaussExpect1D f := by
    have hrew : (fun x => f (-x)) = fun x => (-1 : ℝ) * f x := by ext x; rw [hodd x]; ring
    rw [hrew, gaussExpect1D_const_mul (-1) hf]; ring
  linarith

lemma gaussExpect1D_id : gaussExpect1D (fun x => x) = 0 :=
  gaussExpect1D_odd_eq_zero
    (impIntegrable_poly_gaussPdf continuous_id (C := 1) (m := 1) zero_le_one (fun x => by simp))
    (fun _ => rfl)

lemma hasDerivAt_neg_id_mul_gaussPdf (x : ℝ) :
    HasDerivAt (fun t => -t * gaussPdf t) ((x ^ 2 - 1) * gaussPdf x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := hasDerivAt_neg_real (hasDerivAt_id x)
  have hm := hasDerivAt_mul_real h1 (hasDerivAt_gaussPdf x)
  convert hm using 1; ring

lemma gaussExpect1D_sq : gaussExpect1D (fun x => x ^ 2) = 1 := by
  have hint_sq : ImpIntegrable (fun x => x ^ 2 * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one
      (fun x => by rw [abs_of_nonneg (sq_nonneg x), ← sq_abs]; linarith)
  have hint_1 : ImpIntegrable (fun x => (1 : ℝ) * gaussPdf x) := by
    simpa using (⟨gaussZ, hasImpInt_gaussPdf⟩ : ImpIntegrable gaussPdf)
  have hdiff_zero : impInt (fun x => (x ^ 2 - 1) * gaussPdf x) = 0 := by
    have hr : ∀ R : ℝ, 0 < R →
        HasRInt (fun x => (x ^ 2 - 1) * gaussPdf x) (-R) R (-2 * R * gaussPdf R) := fun R hR => by
      have hf : Continuous (fun x => (x ^ 2 - 1) * gaussPdf x) :=
        ((continuous_pow 2).sub continuous_const).mul continuous_gaussPdf
      have hF : Continuous (fun x => -x * gaussPdf x) := continuous_id.neg.mul continuous_gaussPdf
      have hftc := hasRInt_of_hasDerivAt (a := -R) (b := R) (by linarith) hf.continuousOn hF.continuousOn
        (fun x _ => hasDerivAt_neg_id_mul_gaussPdf x)
      convert hftc using 1
      rw [gaussPdf_neg]; ring
    have hlim : Tendsto (fun R : ℝ => -2 * R * gaussPdf R) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_mul_gaussPdf_atTop 1).const_mul (-2 : ℝ)
      simpa [mul_assoc] using h1
    have himp : HasImpInt (fun x => (x ^ 2 - 1) * gaussPdf x) 0 := by
      refine ⟨fun R hR => ⟨_, hr R hR⟩, hlim.congr' ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (rInt_eq_of_hasRInt (hr R hR)).symm
    exact impInt_eq_of_hasImpInt himp
  have hsub := gaussExpect1D_sub hint_sq hint_1
  rw [gaussExpect1D_one] at hsub
  have h0 : gaussExpect1D (fun x => x ^ 2 - 1) = 0 := by
    unfold gaussExpect1D; rw [hdiff_zero, mul_zero]
  linarith

lemma gaussExpect1D_pow4 : gaussExpect1D (fun x => x ^ 4) = 3 := by
  have hint_4 : ImpIntegrable (fun x => x ^ 4 * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_pow 4) (C := 1) (m := 4) zero_le_one
      (fun x => by rw [abs_of_nonneg (by positivity), show |x| ^ 4 = x ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]; linarith)
  have hint_3 : ImpIntegrable (fun x => (3 : ℝ) * gaussPdf x) :=
    ⟨3 * gaussZ, hasImpInt_const_mul 3 hasImpInt_gaussPdf⟩
  have hdiff_zero : impInt (fun x => (x ^ 4 - 3) * gaussPdf x) = 0 := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t => -(t ^ 3 + 3 * t) * gaussPdf t) ((x ^ 4 - 3) * gaussPdf x) x := by
      intro x
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
      have hp1 : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by
        simpa [mul_one] using hasDerivAt_const_mul_real 3 (hasDerivAt_id x)
      have hneg := hasDerivAt_neg_real (hasDerivAt_add_real hp3 hp1)
      have hm := hasDerivAt_mul_real hneg (hasDerivAt_gaussPdf x)
      convert hm using 1; ring
    have hr : ∀ R : ℝ, 0 < R →
        HasRInt (fun x => (x ^ 4 - 3) * gaussPdf x) (-R) R (-2 * (R ^ 3 + 3 * R) * gaussPdf R) := fun R hR => by
      have hf : Continuous (fun x => (x ^ 4 - 3) * gaussPdf x) :=
        ((continuous_pow 4).sub continuous_const).mul continuous_gaussPdf
      have hF : Continuous (fun x => -(x ^ 3 + 3 * x) * gaussPdf x) :=
        (((continuous_pow 3).add (continuous_const.mul continuous_id)).neg).mul continuous_gaussPdf
      have hftc := hasRInt_of_hasDerivAt (a := -R) (b := R) (by linarith) hf.continuousOn hF.continuousOn (fun x _ => hderiv x)
      convert hftc using 1
      rw [gaussPdf_neg]; ring
    have hlim : Tendsto (fun R : ℝ => -2 * (R ^ 3 + 3 * R) * gaussPdf R) atTop (𝓝 0) := by
      have h3 := (tendsto_pow_mul_gaussPdf_atTop 3).const_mul (-2 : ℝ)
      have h1 := (tendsto_pow_mul_gaussPdf_atTop 1).const_mul (-6 : ℝ)
      have hs := h3.add h1
      simp only [mul_zero, add_zero] at hs
      refine hs.congr fun R => ?_; ring
    have himp : HasImpInt (fun x => (x ^ 4 - 3) * gaussPdf x) 0 := by
      refine ⟨fun R hR => ⟨_, hr R hR⟩, hlim.congr' ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (rInt_eq_of_hasRInt (hr R hR)).symm
    exact impInt_eq_of_hasImpInt himp
  have hsub := gaussExpect1D_sub hint_4 hint_3
  rw [gaussExpect1D_const 3] at hsub
  have h0 : gaussExpect1D (fun x => x ^ 4 - 3) = 0 := by
    unfold gaussExpect1D; rw [hdiff_zero, mul_zero]
  linarith

/-! ### 5.3 2D Gaussian Fubini and 2D Givens Rotation Invariance (LDU Shear) -/

/-- 2D Gaussian Fubini for continuous polynomial-growth functions. -/
lemma gaussExpect1D_swap_of_poly {H : ℝ × ℝ → ℝ} (hH : Continuous H) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x y : ℝ, |H (x, y)| ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m)) :
    gaussExpect1D (fun x => gaussExpect1D (fun y => H (x, y))) =
      gaussExpect1D (fun y => gaussExpect1D (fun x => H (x, y))) := by
  obtain ⟨K, hK, hKbd⟩ := gaussPdf_poly_tail m
  let G : ℝ × ℝ → ℝ := fun p => H p * gaussPdf p.1 * gaussPdf p.2
  have hGc : Continuous G := (hH.mul (continuous_gaussPdf.comp continuous_fst)).mul
    (continuous_gaussPdf.comp continuous_snd)
  have hGbd : ∀ x y : ℝ, |G (x, y)| ≤ (C * K ^ 2) / ((1 + x ^ 2) * (1 + y ^ 2)) := fun x y => by
    dsimp only [G]
    rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos x), abs_of_pos (gaussPdf_pos y)]
    calc |H (x, y)| * gaussPdf x * gaussPdf y
        ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m) * gaussPdf x * gaussPdf y := by
          have h1 := mul_le_mul_of_nonneg_right (hbd x y) (gaussPdf_nonneg x)
          exact mul_le_mul_of_nonneg_right h1 (gaussPdf_nonneg y)
      _ = C * ((1 + |x| ^ m) * gaussPdf x) * ((1 + |y| ^ m) * gaussPdf y) := by ring
      _ ≤ C * (K / (1 + x ^ 2)) * (K / (1 + y ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left (hKbd x) hC
          exact mul_le_mul h1 (hKbd y) (by positivity [gaussPdf_nonneg y]) (by positivity)
      _ = (C * K ^ 2) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
          field_simp [show (1 + x ^ 2 : ℝ) ≠ 0 by positivity, show (1 + y ^ 2 : ℝ) ≠ 0 by positivity]
  have hswap := impInt_swap_of_sep_tail hGc (by positivity) hGbd
  have hinner_imp_x : ImpIntegrable (fun x => impInt (fun y => G (x, y))) :=
    (impIntegrable_slice_of_sep_tail hGc (by positivity) hGbd).2.1
  have hinner_imp_y : ImpIntegrable (fun y => impInt (fun x => G (x, y))) := by
    have hsw := (impIntegrable_slice_of_sep_tail (G := fun p => G (p.2, p.1))
      (hGc.comp continuous_swap) (M := C * K ^ 2) (by positivity)
      (fun y x => by rw [mul_comm (1 + y ^ 2)]; exact hGbd x y)).2.1
    simpa using hsw
  have hlhs : gaussExpect1D (fun x => gaussExpect1D (fun y => H (x, y))) =
      (gaussZ⁻¹) ^ 2 * impInt (fun x => impInt (fun y => G (x, y))) := by
    unfold gaussExpect1D
    have hinner : ∀ x : ℝ, gaussZ⁻¹ * impInt (fun y => H (x, y) * gaussPdf y) * gaussPdf x =
        gaussZ⁻¹ * impInt (fun y => G (x, y)) := fun x => by
      have hi : ImpIntegrable (fun y => H (x, y) * gaussPdf y) :=
        impIntegrable_poly_gaussPdf (hH.comp (continuous_const.prodMk continuous_id))
          (C := C * (1 + |x| ^ m)) (m := m) (by positivity) (fun y => by simpa [mul_assoc] using hbd x y)
      have heq : (fun y => G (x, y)) = fun y => gaussPdf x * (H (x, y) * gaussPdf y) := by
        ext y; dsimp only [G]; ring
      rw [heq, impInt_const_mul (gaussPdf x) hi]; ring
    simp_rw [hinner]
    rw [impInt_const_mul gaussZ⁻¹ hinner_imp_x]; ring
  have hrhs : gaussExpect1D (fun y => gaussExpect1D (fun x => H (x, y))) =
      (gaussZ⁻¹) ^ 2 * impInt (fun y => impInt (fun x => G (x, y))) := by
    unfold gaussExpect1D
    have hinner : ∀ y : ℝ, gaussZ⁻¹ * impInt (fun x => H (x, y) * gaussPdf x) * gaussPdf y =
        gaussZ⁻¹ * impInt (fun x => G (x, y)) := fun y => by
      have hi : ImpIntegrable (fun x => H (x, y) * gaussPdf x) :=
        impIntegrable_poly_gaussPdf (hH.comp (continuous_id.prodMk continuous_const))
          (C := C * (1 + |y| ^ m)) (m := m) (by positivity) (fun x => by have := hbd x y; linarith)
      have heq : (fun x => G (x, y)) = fun x => gaussPdf y * (H (x, y) * gaussPdf x) := by
        ext x; dsimp only [G]; ring
      rw [heq, impInt_const_mul (gaussPdf y) hi]; ring
    simp_rw [hinner]
    rw [impInt_const_mul gaussZ⁻¹ hinner_imp_y]; ring
  rw [hlhs, hrhs, hswap]

private lemma poly_abs_linear_bound (a b : ℝ) (m : ℕ) :
    ∃ K > 0, ∀ u v : ℝ, 1 + |a * u + b * v| ^ m ≤ K * (1 + |u| ^ m) * (1 + |v| ^ m) := by
  set M : ℝ := max |a| |b| + 1
  have hM : 0 < M := by positivity
  refine ⟨(2 * M) ^ m + 1, by positivity, fun u v => ?_⟩
  have hlin : |a * u + b * v| ≤ M * (|u| + |v|) := by
    have h1 := abs_add_le (a * u) (b * v)
    rw [abs_mul, abs_mul] at h1
    have ha : |a| ≤ M := by linarith [le_max_left |a| |b|]
    have hb : |b| ≤ M := by linarith [le_max_right |a| |b|]
    nlinarith [abs_nonneg u, abs_nonneg v]
  have hsum : |u| + |v| ≤ 2 * max |u| |v| := by
    linarith [le_max_left |u| |v|, le_max_right |u| |v|]
  have hpow : |a * u + b * v| ^ m ≤ (2 * M) ^ m * (max |u| |v|) ^ m := by
    calc |a * u + b * v| ^ m ≤ (2 * M * max |u| |v|) ^ m :=
          pow_le_pow_left₀ (abs_nonneg _) (by nlinarith) m
      _ = (2 * M) ^ m * (max |u| |v|) ^ m := mul_pow _ _ _
  have hmax : (max |u| |v|) ^ m ≤ |u| ^ m + |v| ^ m := by
    rcases le_total |u| |v| with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg u) m]
    · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg v) m]
  have hprod : 1 + |u| ^ m + |v| ^ m ≤ (1 + |u| ^ m) * (1 + |v| ^ m) := by
    nlinarith [pow_nonneg (abs_nonneg u) m, pow_nonneg (abs_nonneg v) m]
  have h1 : 1 ≤ (1 + |u| ^ m) * (1 + |v| ^ m) := by
    nlinarith [pow_nonneg (abs_nonneg u) m, pow_nonneg (abs_nonneg v) m]
  nlinarith [pow_nonneg (show 0 ≤ 2 * M by positivity) m, pow_nonneg (abs_nonneg u) m,
    pow_nonneg (abs_nonneg v) m]

private lemma gaussExpect2D_givens_zero {H : ℝ × ℝ → ℝ} (hH : Continuous H) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x y : ℝ, |H (x, y)| ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m)) {s : ℝ} (hs : s ^ 2 = 1) :
    gaussExpect1D (fun x => gaussExpect1D (fun y => H (0 * x - s * y, s * x + 0 * y))) =
      gaussExpect1D (fun x => gaussExpect1D (fun y => H (x, y))) := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · have hrew : ∀ x y, H (0 * x - 1 * y, 1 * x + 0 * y) = H (-y, x) := fun x y => by simp
    calc gaussExpect1D (fun x => gaussExpect1D (fun y => H (0 * x - 1 * y, 1 * x + 0 * y)))
        = gaussExpect1D (fun x => gaussExpect1D (fun y => H (-y, x))) :=
          gaussExpect1D_congr fun x => gaussExpect1D_congr fun y => hrew x y
      _ = gaussExpect1D (fun x => gaussExpect1D (fun y => H (y, x))) := by
          refine gaussExpect1D_congr fun x => ?_
          exact gaussExpect1D_neg_arg (f := fun y => H (y, x))
            (impIntegrable_poly_gaussPdf (hH.comp (continuous_id.prodMk continuous_const))
              (C := C * (1 + |x| ^ m)) (m := m) (by positivity)
              (fun y => (hbd y x).trans_eq (by ring)))
      _ = gaussExpect1D (fun y => gaussExpect1D (fun x => H (y, x))) :=
          gaussExpect1D_swap_of_poly (H := fun p => H (p.2, p.1)) (hH.comp continuous_swap) hC
            (fun x y => (hbd y x).trans_eq (by ring))
  · have hrew : ∀ x y, H (0 * x - (-1) * y, (-1) * x + 0 * y) = H (y, -x) := fun x y => by simp
    have hsw_neg_c : Continuous (fun p : ℝ × ℝ => H (p.2, -p.1)) :=
      hH.comp (continuous_snd.prodMk continuous_fst.neg)
    have hsw_neg_bd : ∀ x y : ℝ, |H (y, -x)| ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m) := fun x y => by
      have h := hbd y (-x); rw [abs_neg] at h; exact h.trans_eq (by ring)
    calc gaussExpect1D (fun x => gaussExpect1D (fun y => H (0 * x - (-1) * y, (-1) * x + 0 * y)))
        = gaussExpect1D (fun x => gaussExpect1D (fun y => H (y, -x))) :=
          gaussExpect1D_congr fun x => gaussExpect1D_congr fun y => hrew x y
      _ = gaussExpect1D (fun y => gaussExpect1D (fun x => H (y, -x))) :=
          gaussExpect1D_swap_of_poly (H := fun p => H (p.2, -p.1)) hsw_neg_c hC hsw_neg_bd
      _ = gaussExpect1D (fun y => gaussExpect1D (fun x => H (y, x))) := by
          refine gaussExpect1D_congr fun y => ?_
          exact gaussExpect1D_neg_arg (f := fun x => H (y, x))
            (impIntegrable_poly_gaussPdf (hH.comp (continuous_const.prodMk continuous_id))
              (C := C * (1 + |y| ^ m)) (m := m) (by positivity)
              (fun x => (hbd y x).trans_eq (by ring)))

private lemma gaussExpect2D_givens_step3 {H : ℝ × ℝ → ℝ} (hH : Continuous H) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x y : ℝ, |H (x, y)| ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m))
    {c s : ℝ} (hc0 : c ≠ 0) (u : ℝ) :
    impInt (fun y => |c|⁻¹ * H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c)) =
      gaussPdf u * impInt (fun v => H (u, v) * gaussPdf v) := by
  have hc_abs_pos : 0 < |c| := abs_pos.mpr hc0
  let gu : ℝ → ℝ := fun v => H (u, v) * gaussPdf u * gaussPdf v
  have hgu_c : Continuous gu :=
    ((hH.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul continuous_gaussPdf
  have hv_int : ImpIntegrable (fun v => H (u, v) * gaussPdf v) :=
    impIntegrable_poly_gaussPdf (hH.comp (continuous_const.prodMk continuous_id))
      (C := C * (1 + |u| ^ m)) (m := m) (by positivity) (fun v => by simpa [mul_assoc] using hbd u v)
  obtain ⟨Kv, hKv, hKv_bd⟩ := gaussPdf_poly_tail m
  have hgu_tail : ∀ v : ℝ, 1 ≤ |v| → |gu v| ≤ (C * (1 + |u| ^ m) * gaussPdf u * Kv) / v ^ 2 := fun v hv => by
    dsimp only [gu]
    rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos u), abs_of_pos (gaussPdf_pos v)]
    have hv2 : 0 < v ^ 2 := by rw [← sq_abs]; positivity
    calc |H (u, v)| * gaussPdf u * gaussPdf v
        ≤ C * (1 + |u| ^ m) * (1 + |v| ^ m) * gaussPdf u * gaussPdf v := by
          have h1 := mul_le_mul_of_nonneg_right (hbd u v) (gaussPdf_nonneg u)
          exact mul_le_mul_of_nonneg_right h1 (gaussPdf_nonneg v)
      _ = (C * (1 + |u| ^ m) * gaussPdf u) * ((1 + |v| ^ m) * gaussPdf v) := by ring
      _ ≤ (C * (1 + |u| ^ m) * gaussPdf u) * (Kv / (1 + v ^ 2)) :=
          mul_le_mul_of_nonneg_left (hKv_bd v) (by positivity [gaussPdf_nonneg u])
      _ = (C * (1 + |u| ^ m) * gaussPdf u * Kv) / (1 + v ^ 2) := by ring
      _ ≤ (C * (1 + |u| ^ m) * gaussPdf u * Kv) / v ^ 2 :=
          div_le_div_of_nonneg_left (by positivity [gaussPdf_nonneg u]) hv2 (by linarith)
  have hshift : HasImpInt (fun t => gu (t + s * u / c)) (impInt gu) :=
    impInt_add_const_of_continuous_tail (s * u / c) (by positivity [gaussPdf_nonneg u]) hgu_c hgu_tail
  have hscale : HasImpInt (fun y => gu (c⁻¹ * y + s * u / c)) (|c⁻¹|⁻¹ * impInt gu) :=
    hasImpInt_const_mul_arg (f := fun t => gu (t + s * u / c)) (inv_ne_zero hc0) hshift
  have hmul : HasImpInt (fun y => |c|⁻¹ * gu (c⁻¹ * y + s * u / c)) (|c|⁻¹ * (|c⁻¹|⁻¹ * impInt gu)) :=
    hasImpInt_const_mul |c|⁻¹ hscale
  have hsimp_val : |c|⁻¹ * (|c⁻¹|⁻¹ * impInt gu) = impInt gu := by
    rw [abs_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hc_abs_pos.ne', one_mul]
  rw [hsimp_val] at hmul
  have hmatch : ∀ y : ℝ, |c|⁻¹ * gu (c⁻¹ * y + s * u / c) =
      |c|⁻¹ * H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c) := fun y => by
    dsimp only [gu]
    have harg : c⁻¹ * y + s * u / c = (s * u + y) / c := by field_simp [hc0]; ring
    rw [harg]; ring
  have hG_has : HasImpInt (fun y => |c|⁻¹ * H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c))
      (impInt gu) := hasImpInt_congr hmatch hmul
  rw [impInt_eq_of_hasImpInt hG_has]
  have hgu_eq : gu = fun v => gaussPdf u * (H (u, v) * gaussPdf v) := by ext v; dsimp only [gu]; ring
  rw [hgu_eq, impInt_const_mul (gaussPdf u) hv_int]

/-- 2D Givens rotation invariance of standard 2D Gaussian expectation via LDU shear factorization. -/
theorem gaussExpect2D_givens {H : ℝ × ℝ → ℝ} (hH : Continuous H) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ x y : ℝ, |H (x, y)| ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m))
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    gaussExpect1D (fun x => gaussExpect1D (fun y => H (c * x - s * y, s * x + c * y))) =
      gaussExpect1D (fun x => gaussExpect1D (fun y => H (x, y))) := by
  by_cases hc0 : c = 0
  · subst hc0; exact gaussExpect2D_givens_zero hH hC hbd (by linarith)
  obtain ⟨K1, hK1, hlin1⟩ := poly_abs_linear_bound c (-s) m
  obtain ⟨K2, hK2, hlin2⟩ := poly_abs_linear_bound s c m
  have hrot_bd : ∀ x y : ℝ, |H (c * x - s * y, s * x + c * y)| ≤
      (C * K1 * K2 * 4) * (1 + |x| ^ (2 * m)) * (1 + |y| ^ (2 * m)) := by
    intro x y
    have h0 := hbd (c * x - s * y) (s * x + c * y)
    have h1 : 1 + |c * x - s * y| ^ m ≤ K1 * (1 + |x| ^ m) * (1 + |y| ^ m) := by
      have := hlin1 x y; convert this using 3; ring
    have h2 := hlin2 x y
    have hsq : ∀ t : ℝ, (1 + |t| ^ m) ^ 2 ≤ 2 * (1 + |t| ^ (2 * m)) := fun t => by
      have hpow : (|t| ^ m) ^ 2 = |t| ^ (2 * m) := by rw [← pow_mul, mul_comm]
      nlinarith [sq_nonneg (|t| ^ m - 1)]
    have hmul1 : (1 + |c * x - s * y| ^ m) * (1 + |s * x + c * y| ^ m) ≤
        K1 * K2 * (1 + |x| ^ m) ^ 2 * (1 + |y| ^ m) ^ 2 := by
      calc (1 + |c * x - s * y| ^ m) * (1 + |s * x + c * y| ^ m)
          ≤ (K1 * (1 + |x| ^ m) * (1 + |y| ^ m)) * (K2 * (1 + |x| ^ m) * (1 + |y| ^ m)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = K1 * K2 * (1 + |x| ^ m) ^ 2 * (1 + |y| ^ m) ^ 2 := by ring
    have hmul2 : (1 + |x| ^ m) ^ 2 * (1 + |y| ^ m) ^ 2 ≤
        4 * (1 + |x| ^ (2 * m)) * (1 + |y| ^ (2 * m)) := by
      have hprod := mul_le_mul (hsq x) (hsq y) (by positivity) (by positivity)
      linarith
    have hmul3 : C * ((1 + |c * x - s * y| ^ m) * (1 + |s * x + c * y| ^ m)) ≤
        C * (K1 * K2 * (4 * (1 + |x| ^ (2 * m)) * (1 + |y| ^ (2 * m)))) :=
      mul_le_mul_of_nonneg_left (hmul1.trans (by
        have := mul_le_mul_of_nonneg_left hmul2 (show 0 ≤ K1 * K2 by positivity)
        linarith)) hC
    linarith
  have hrot_cont : Continuous (fun p : ℝ × ℝ => H (c * p.1 - s * p.2, s * p.1 + c * p.2)) :=
    hH.comp (((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
  have hc_abs_pos : 0 < |c| := abs_pos.mpr hc0
  have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
  have hs_lt_one : |s| < 1 := by
    have h2 : s ^ 2 < 1 ^ 2 := by linarith
    exact (sq_lt_sq.mp h2).trans_eq (abs_of_pos zero_lt_one)
  rw [gaussExpect1D_swap_of_poly (H := fun p => H (c * p.1 - s * p.2, s * p.1 + c * p.2))
    hrot_cont (by positivity) hrot_bd]
  let G : ℝ × ℝ → ℝ := fun p =>
    |c|⁻¹ * H (p.1, (s * p.1 + p.2) / c) * gaussPdf p.1 * gaussPdf ((s * p.1 + p.2) / c)
  have hGc : Continuous G := by
    have hlin : Continuous (fun p : ℝ × ℝ => (s * p.1 + p.2) / c) :=
      ((continuous_const.mul continuous_fst).add continuous_snd).div_const c
    exact ((continuous_const.mul (hH.comp (continuous_fst.prodMk hlin))).mul
      (continuous_gaussPdf.comp continuous_fst)).mul (continuous_gaussPdf.comp hlin)
  set α : ℝ := (1 - |s|) / (2 * c ^ 2)
  have hα_pos : 0 < α := div_pos (by linarith) (by positivity)
  have hquad : ∀ u y : ℝ,
      gaussPdf u * gaussPdf ((s * u + y) / c) ≤ rexp (-(α * u ^ 2)) * rexp (-(α * y ^ 2)) := by
    intro u y
    unfold gaussPdf
    rw [← rexp_add, ← rexp_add]
    apply rexp_mono
    have hcross : 2 * s * u * y ≥ -|s| * (u ^ 2 + y ^ 2) := by
      have h1 : -|s * (2 * u * y)| ≤ s * (2 * u * y) := neg_abs_le _
      have h2 : |s * (2 * u * y)| = |s| * (2 * |u| * |y|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two]
      have h3 : 2 * |u| * |y| ≤ u ^ 2 + y ^ 2 := by
        nlinarith [sq_nonneg (|u| - |y|), sq_abs u, sq_abs y]
      have h4 : |s| * (2 * |u| * |y|) ≤ |s| * (u ^ 2 + y ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg s)
      linarith
    have hid : -(u ^ 2) / 2 + -(((s * u + y) / c) ^ 2) / 2 =
        -(u ^ 2 + 2 * s * u * y + y ^ 2) / (2 * c ^ 2) := by
      have hnum : c ^ 2 * u ^ 2 + (s * u + y) ^ 2 = (c ^ 2 + s ^ 2) * u ^ 2 + 2 * s * u * y + y ^ 2 := by ring
      rw [hcs, one_mul] at hnum
      field_simp [hc0]; linarith
    rw [hid]
    have hrhs : -(α * u ^ 2) + -(α * y ^ 2) = -((1 - |s|) * (u ^ 2 + y ^ 2)) / (2 * c ^ 2) := by
      dsimp only [α]; field_simp [hc0]; ring
    rw [hrhs, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  obtain ⟨Ks, hKs, hlin_s⟩ := poly_abs_linear_bound (s / c) (1 / c) m
  obtain ⟨Ka, hKa, hKa_bd⟩ := exp_neg_alpha_sq_poly_bound hα_pos (2 * m)
  have hGbd : ∀ u y : ℝ, |G (u, y)| ≤ (|c|⁻¹ * C * Ks * 4 * Ka ^ 2) / ((1 + u ^ 2) * (1 + y ^ 2)) := by
    intro u y
    dsimp only [G]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hc_abs_pos),
      abs_of_pos (gaussPdf_pos u), abs_of_pos (gaussPdf_pos _)]
    have hH0 := hbd u ((s * u + y) / c)
    have hlin' : 1 + |(s * u + y) / c| ^ m ≤ Ks * (1 + |u| ^ m) * (1 + |y| ^ m) := by
      have := hlin_s u y; convert this using 3; ring
    have hsq_u : (1 + |u| ^ m) ^ 2 ≤ 2 * (1 + |u| ^ (2 * m)) := by
      have : (|u| ^ m) ^ 2 = |u| ^ (2 * m) := by rw [← pow_mul, mul_comm]
      nlinarith [sq_nonneg (|u| ^ m - 1)]
    have hy_le2 : 1 + |y| ^ m ≤ 2 * (1 + |y| ^ (2 * m)) := by
      by_cases hy1 : |y| ≤ 1
      · linarith [pow_le_one₀ (abs_nonneg y) hy1 (n := m), pow_nonneg (abs_nonneg y) (2 * m)]
      · push_neg at hy1
        have hpow := pow_le_pow_right₀ hy1.le (show m ≤ 2 * m by omega)
        linarith [pow_nonneg (abs_nonneg y) (2 * m)]
    have hH1 : |H (u, (s * u + y) / c)| ≤ C * Ks * 4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m)) := by
      have ha : (1 + |u| ^ m) * (1 + |(s * u + y) / c| ^ m) ≤
          Ks * ((1 + |u| ^ m) ^ 2 * (1 + |y| ^ m)) :=
        (mul_le_mul_of_nonneg_left hlin' (show 0 ≤ 1 + |u| ^ m by positivity)).trans_eq (by ring)
      have hb : (1 + |u| ^ m) ^ 2 * (1 + |y| ^ m) ≤ 4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m)) :=
        (mul_le_mul hsq_u hy_le2 (by positivity) (by positivity)).trans_eq (by ring)
      have h1 : Ks * ((1 + |u| ^ m) ^ 2 * (1 + |y| ^ m)) ≤
          Ks * (4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m))) :=
        mul_le_mul_of_nonneg_left hb hKs.le
      have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hC
      calc |H (u, (s * u + y) / c)| ≤ C * ((1 + |u| ^ m) * (1 + |(s * u + y) / c| ^ m)) :=
            hH0.trans_eq (by ring)
        _ ≤ C * (Ks * (4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m)))) := h2
        _ = C * Ks * 4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m)) := by ring
    have hKa_u : (1 + |u| ^ (2 * m)) * rexp (-(α * u ^ 2)) ≤ Ka / (1 + u ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith [hKa_bd u]
    have hKa_y : (1 + |y| ^ (2 * m)) * rexp (-(α * y ^ 2)) ≤ Ka / (1 + y ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith [hKa_bd y]
    have hq := hquad u y
    calc |c|⁻¹ * |H (u, (s * u + y) / c)| * gaussPdf u * gaussPdf ((s * u + y) / c)
        = |c|⁻¹ * |H (u, (s * u + y) / c)| * (gaussPdf u * gaussPdf ((s * u + y) / c)) := by ring
      _ ≤ |c|⁻¹ * (C * Ks * 4 * (1 + |u| ^ (2 * m)) * (1 + |y| ^ (2 * m))) *
            (rexp (-(α * u ^ 2)) * rexp (-(α * y ^ 2))) := by
          have h1 := mul_le_mul_of_nonneg_left hH1 (inv_nonneg.mpr hc_abs_pos.le)
          exact mul_le_mul h1 hq (mul_nonneg (gaussPdf_nonneg _) (gaussPdf_nonneg _)) (by positivity)
      _ = (|c|⁻¹ * C * Ks * 4) * ((1 + |u| ^ (2 * m)) * rexp (-(α * u ^ 2))) *
            ((1 + |y| ^ (2 * m)) * rexp (-(α * y ^ 2))) := by ring
      _ ≤ (|c|⁻¹ * C * Ks * 4) * (Ka / (1 + u ^ 2)) * (Ka / (1 + y ^ 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hKa_u (by positivity : 0 ≤ |c|⁻¹ * C * Ks * 4)
          exact mul_le_mul h1 hKa_y (by positivity [rexp_pos (-(α * y ^ 2))]) (by positivity)
      _ = (|c|⁻¹ * C * Ks * 4 * Ka ^ 2) / ((1 + u ^ 2) * (1 + y ^ 2)) := by
          field_simp [show (1 + u ^ 2 : ℝ) ≠ 0 by positivity, show (1 + y ^ 2 : ℝ) ≠ 0 by positivity]
  set MG : ℝ := |c|⁻¹ * C * Ks * 4 * Ka ^ 2
  have hMG_nn : 0 ≤ MG := by positivity
  have hstep2 : ∀ y : ℝ,
      gaussExpect1D (fun x => H (c * x - s * y, s * x + c * y)) * gaussPdf y =
        gaussZ⁻¹ * impInt (fun u => G (u, y)) := by
    intro y
    unfold gaussExpect1D
    have hx_int : ImpIntegrable (fun x => H (c * x - s * y, s * x + c * y) * gaussPdf x) :=
      impIntegrable_poly_gaussPdf (hrot_cont.comp (continuous_id.prodMk continuous_const))
        (C := C * K1 * K2 * 4 * (1 + |y| ^ (2 * m))) (m := 2 * m) (by positivity)
        (fun x => (hrot_bd x y).trans_eq (by ring))
    let fy : ℝ → ℝ := fun u => H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c)
    have hfy_c : Continuous fy := by
      have hlin : Continuous (fun u : ℝ => (s * u + y) / c) :=
        ((continuous_const.mul continuous_id).add continuous_const).div_const c
      exact ((hH.comp (continuous_id.prodMk hlin)).mul continuous_gaussPdf).mul
        (continuous_gaussPdf.comp hlin)
    have hfy_tail : ∀ u : ℝ, 1 ≤ |u| → |fy u| ≤ (|c| * MG) / u ^ 2 := fun u hu => by
      have hG := hGbd u y
      have hGu : |G (u, y)| = |c|⁻¹ * |fy u| := by
        dsimp only [G, fy]
        rw [show |c|⁻¹ * H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c) =
          |c|⁻¹ * (H (u, (s * u + y) / c) * gaussPdf u * gaussPdf ((s * u + y) / c)) by ring,
          abs_mul, abs_of_pos (inv_pos.mpr hc_abs_pos)]
      rw [hGu] at hG
      have h1 : |fy u| ≤ |c| * (MG / ((1 + u ^ 2) * (1 + y ^ 2))) := by
        have := mul_le_mul_of_nonneg_left hG hc_abs_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hc_abs_pos.ne', one_mul] at this
      have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
      calc |fy u| ≤ (|c| * MG) / ((1 + u ^ 2) * (1 + y ^ 2)) := h1.trans_eq (by ring)
        _ ≤ (|c| * MG) / u ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hu2 (by nlinarith [sq_nonneg y])
    have hfy_imp : ImpIntegrable fy := (impIntegrable_of_continuous_tail (by positivity) hfy_c hfy_tail).1
    have hshift : HasImpInt (fun t => fy (t + (-s * y))) (impInt fy) :=
      impInt_add_const_of_continuous_tail (-s * y) (by positivity) hfy_c hfy_tail
    have hscale : HasImpInt (fun x => fy (c * x + (-s * y))) (|c|⁻¹ * impInt fy) :=
      hasImpInt_const_mul_arg (f := fun t => fy (t + (-s * y))) hc0 hshift
    have hmatch : ∀ x : ℝ, fy (c * x + (-s * y)) =
        gaussPdf y * (H (c * x - s * y, s * x + c * y) * gaussPdf x) := fun x => by
      dsimp only [fy]
      have harg1 : c * x + (-s * y) = c * x - s * y := by ring
      have harg2 : (s * (c * x - s * y) + y) / c = s * x + c * y := by
        have h1 : s * (c * x - s * y) + y = c * (s * x + c * y) := by
          have : 1 - s ^ 2 = c ^ 2 := by linarith
          calc s * (c * x - s * y) + y = c * s * x + (1 - s ^ 2) * y := by ring
            _ = c * s * x + c ^ 2 * y := by rw [this]
            _ = c * (s * x + c * y) := by ring
        rw [h1, mul_div_cancel_left₀ _ hc0]
      have hpdf : gaussPdf (c * x - s * y) * gaussPdf (s * x + c * y) = gaussPdf x * gaussPdf y := by
        unfold gaussPdf
        rw [← rexp_add, ← rexp_add]
        congr 1
        have hsq : (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = x ^ 2 + y ^ 2 := by
          calc (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by ring
            _ = 1 * (x ^ 2 + y ^ 2) := by rw [hcs]
            _ = x ^ 2 + y ^ 2 := one_mul _
        linarith
      rw [harg1, harg2]
      calc H (c * x - s * y, s * x + c * y) * gaussPdf (c * x - s * y) * gaussPdf (s * x + c * y)
          = H (c * x - s * y, s * x + c * y) * (gaussPdf (c * x - s * y) * gaussPdf (s * x + c * y)) := by ring
        _ = H (c * x - s * y, s * x + c * y) * (gaussPdf x * gaussPdf y) := by rw [hpdf]
        _ = gaussPdf y * (H (c * x - s * y, s * x + c * y) * gaussPdf x) := by ring
    have hscale' : HasImpInt (fun x => gaussPdf y * (H (c * x - s * y, s * x + c * y) * gaussPdf x))
        (|c|⁻¹ * impInt fy) := hasImpInt_congr hmatch hscale
    have hlhs_eq : impInt (fun x => gaussPdf y * (H (c * x - s * y, s * x + c * y) * gaussPdf x)) =
        gaussPdf y * impInt (fun x => H (c * x - s * y, s * x + c * y) * gaussPdf x) :=
      impInt_const_mul (gaussPdf y) hx_int
    have hG_eq : impInt (fun u => G (u, y)) = |c|⁻¹ * impInt fy := by
      have heq : (fun u => G (u, y)) = fun u => |c|⁻¹ * fy u := by
        ext u; dsimp only [G, fy]; ring
      rw [heq, impInt_const_mul |c|⁻¹ hfy_imp]
    have hval := impInt_eq_of_hasImpInt hscale'
    rw [hlhs_eq] at hval
    rw [hG_eq, ← hval]; ring
  have hG_swap := impInt_swap_of_sep_tail hGc hMG_nn hGbd
  have hG_imp_u : ImpIntegrable (fun u => impInt (fun y => G (u, y))) :=
    (impIntegrable_slice_of_sep_tail hGc hMG_nn hGbd).2.1
  have hG_imp_y : ImpIntegrable (fun y => impInt (fun u => G (u, y))) := by
    have hsw := (impIntegrable_slice_of_sep_tail (G := fun p => G (p.2, p.1))
      (hGc.comp continuous_swap) (M := MG) hMG_nn
      (fun y u => by rw [mul_comm (1 + y ^ 2)]; exact hGbd u y)).2.1
    simpa using hsw
  calc gaussExpect1D (fun y => gaussExpect1D (fun x => H (c * x - s * y, s * x + c * y)))
      = gaussZ⁻¹ * impInt (fun y => gaussZ⁻¹ * impInt (fun u => G (u, y))) := by
        unfold gaussExpect1D; congr 1; congr 1; ext y; exact hstep2 y
    _ = gaussZ⁻¹ * (gaussZ⁻¹ * impInt (fun y => impInt (fun u => G (u, y)))) := by
        rw [impInt_const_mul gaussZ⁻¹ hG_imp_y]
    _ = gaussZ⁻¹ * (gaussZ⁻¹ * impInt (fun u => impInt (fun y => G (u, y)))) := by
        rw [← hG_swap]
    _ = gaussZ⁻¹ * impInt (fun u => gaussZ⁻¹ * impInt (fun y => G (u, y))) := by
        rw [impInt_const_mul gaussZ⁻¹ hG_imp_u]
    _ = gaussExpect1D (fun u => gaussExpect1D (fun v => H (u, v))) := by
        unfold gaussExpect1D; congr 1; congr 1; ext u
        rw [gaussExpect2D_givens_step3 hH hC hbd hc0 u]; ring

/-! ### 5.4 Multivariate Gaussian Expectation `gaussExpect` and Full `O(q)` Invariance -/

/-- Recursive standard multivariate Gaussian expectation `E_{g ~ N(0, I_q)}[h(g)]`. -/
noncomputable def gaussExpect : (q : ℕ) → ((Fin q → ℝ) → ℝ) → ℝ
  | 0, h => h Fin.elim0
  | q + 1, h => gaussExpect1D (fun x => gaussExpect q (fun v => h (Fin.cons x v)))

/-- Continuous functions on `ℝ^q` with polynomial growth. -/
def PolyGrowth (q : ℕ) (h : (Fin q → ℝ) → ℝ) : Prop :=
  Continuous h ∧ ∃ C ≥ 0, ∃ m : ℕ, ∀ g : Fin q → ℝ, |h g| ≤ C * (1 + ∑ i : Fin q, |g i| ^ m)

/-- Absolute `m`-th moment `E[|Z|^m]` of a standard normal variable. -/
noncomputable def gaussAbsMoment (m : ℕ) : ℝ := gaussExpect1D (fun t => |t| ^ m)

lemma impIntegrable_abs_pow_gaussPdf (m : ℕ) :
    ImpIntegrable (fun t : ℝ => |t| ^ m * gaussPdf t) :=
  impIntegrable_poly_gaussPdf (continuous_abs.pow m) (C := 1) (m := m) zero_le_one
    (fun t => by rw [abs_of_nonneg (pow_nonneg (abs_nonneg t) m)]; linarith)

lemma gaussAbsMoment_nonneg (m : ℕ) : 0 ≤ gaussAbsMoment m := by
  unfold gaussAbsMoment
  have h0 := gaussExpect1D_mono
    (impIntegrable_poly_gaussPdf (f := fun _ => 0) continuous_const (C := 1) (m := 0) zero_le_one
      (fun _ => by norm_num))
    (impIntegrable_abs_pow_gaussPdf m) (fun t => pow_nonneg (abs_nonneg t) m)
  rwa [gaussExpect1D_const 0] at h0

/-- Parametric continuity of compact 1D Riemann integrals over any topological parameter space. -/
lemma continuous_rInt_param_top {α : Type*} [TopologicalSpace α] {H : α × ℝ → ℝ} {c d : ℝ}
    (hcd : c ≤ d) (hH : Continuous H) :
    Continuous (fun a => rInt c d (fun y => H (a, y))) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hdc1 : 0 < d - c + 1 := by linarith
  set η : ℝ := ε / (2 * (d - c + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hcover : ∀ y ∈ Set.Icc c d, ∃ U ∈ 𝓝 a₀, ∃ V ∈ 𝓝 y, IsOpen V ∧
      ∀ a ∈ U, ∀ y' ∈ V, |H (a, y') - H (a₀, y)| < η / 2 := by
    intro y _
    have hca : ContinuousAt H (a₀, y) := hH.continuousAt
    have hpre : H ⁻¹' Metric.ball (H (a₀, y)) (η / 2) ∈ 𝓝 (a₀, y) :=
      hca (Metric.ball_mem_nhds _ (by positivity))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨U, hU, V₀, hV₀, hsub⟩ := hpre
    obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_nhds_iff.mp hV₀
    refine ⟨U, hU, V, hV_open.mem_nhds hyV, hV_open, fun a ha y' hy' => ?_⟩
    have hmem : H (a, y') ∈ Metric.ball (H (a₀, y)) (η / 2) := hsub ⟨ha, hV_sub hy'⟩
    simpa [Metric.mem_ball, Real.dist_eq] using hmem
  choose U hU V hV hV_open hUV using fun y : Set.Icc c d => hcover y.1 y.2
  have hopen_cov : Set.Icc c d ⊆ ⋃ y : Set.Icc c d, V y := fun y hy =>
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_of_mem_nhds (hV ⟨y, hy⟩)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun y : Set.Icc c d => V y) hV_open hopen_cov
  have hU_inter : (⋂ y ∈ s, U y) ∈ 𝓝 a₀ := (Filter.biInter_finset_mem s).mpr fun y _ => hU y
  refine Filter.Eventually.mono hU_inter fun a ha => ?_
  rw [Real.dist_eq]
  have hslice_a : ContinuousOn (fun y => H (a, y)) (Set.Icc c d) :=
    (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hslice_0 : ContinuousOn (fun y => H (a₀, y)) (Set.Icc c d) :=
    (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
  have ha_int := hasRInt_rInt (rIntegrable_of_continuousOn hcd hslice_a)
  have h0_int := hasRInt_rInt (rIntegrable_of_continuousOn hcd hslice_0)
  have hpt : ∀ y ∈ Set.Icc c d, |H (a, y) - H (a₀, y)| ≤ η := by
    intro y hy
    obtain ⟨yi, hyi_s, hyV⟩ := Set.mem_iUnion₂.mp (hs hy)
    have haU : a ∈ U yi := (Set.mem_iInter₂.mp ha) yi hyi_s
    have ha0U : a₀ ∈ U yi := mem_of_mem_nhds (hU yi)
    have h1 := hUV yi a haU y hyV
    have h2 := hUV yi a₀ ha0U y hyV
    have htri := abs_sub_le (H (a, y)) (H (a₀, yi.1)) (H (a₀, y))
    rw [abs_sub_comm (H (a₀, yi.1)) (H (a₀, y))] at htri
    linarith
  have hbd := abs_hasRInt_le_const hcd (hasRInt_sub ha_int h0_int) hpt
  have hlt : η * (d - c) < ε := by
    dsimp only [η]
    have hrew : ε / (2 * (d - c + 1)) * (d - c) = (ε / 2) * ((d - c) / (d - c + 1)) := by
      field_simp [hdc1.ne']
    rw [hrew]
    have hfrac : (d - c) / (d - c + 1) < 1 := by rw [div_lt_one hdc1]; linarith
    nlinarith
  exact hbd.trans_lt hlt

/-- Parametric continuity of improper 1D integrals over any topological space with locally uniform `M/y^2` tail. -/
lemma continuous_impInt_param_top {α : Type*} [TopologicalSpace α] {H : α × ℝ → ℝ} (hH : Continuous H)
    (htail : ∀ a₀ : α, ∃ U ∈ 𝓝 a₀, ∃ M ≥ 0, ∀ a ∈ U, ∀ y : ℝ, 1 ≤ |y| → |H (a, y)| ≤ M / y ^ 2) :
    Continuous (fun a => impInt (fun y => H (a, y))) := by
  rw [continuous_iff_continuousAt]
  intro a₀
  obtain ⟨U, hU, M, hM, hM_bd⟩ := htail a₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  set R : ℝ := max 1 (6 * M / ε + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_err : 2 * M / R < ε / 3 := by
    have hRpos : 0 < R := by linarith
    have hR_big : 6 * M / ε < R := lt_of_lt_of_le (by linarith) (le_max_right 1 _)
    have hmul : 6 * M < R * ε := (div_lt_iff₀ hε).mp hR_big
    rw [div_lt_iff₀ hRpos]; linarith
  have hcont_r : Continuous (fun a => rInt (-R) R (fun y => H (a, y))) :=
    continuous_rInt_param_top (by linarith) hH
  have hnear : ∀ᶠ a in 𝓝 a₀, |rInt (-R) R (fun y => H (a, y)) - rInt (-R) R (fun y => H (a₀, y))| < ε / 3 := by
    have h := (Metric.continuousAt_iff'.mp (hcont_r.continuousAt (x := a₀))) (ε / 3) (by positivity)
    exact h.mono fun a ha => by simpa [Real.dist_eq] using ha
  filter_upwards [hU, hnear] with a haU ha_near
  rw [Real.dist_eq]
  have ha0U : a₀ ∈ U := mem_of_mem_nhds hU
  have ha_slice : Continuous (fun y => H (a, y)) := hH.comp (continuous_const.prodMk continuous_id)
  have ha0_slice : Continuous (fun y => H (a₀, y)) := hH.comp (continuous_const.prodMk continuous_id)
  have herr_a := (impIntegrable_of_continuous_tail hM ha_slice (hM_bd a haU)).2 R hR1
  have herr_a0 := (impIntegrable_of_continuous_tail hM ha0_slice (hM_bd a₀ ha0U)).2 R hR1
  have htri : |impInt (fun y => H (a, y)) - impInt (fun y => H (a₀, y))| ≤
      |impInt (fun y => H (a, y)) - rInt (-R) R (fun y => H (a, y))| +
      |rInt (-R) R (fun y => H (a, y)) - rInt (-R) R (fun y => H (a₀, y))| +
      |impInt (fun y => H (a₀, y)) - rInt (-R) R (fun y => H (a₀, y))| := by
    have hrew : impInt (fun y => H (a, y)) - impInt (fun y => H (a₀, y)) =
        (impInt (fun y => H (a, y)) - rInt (-R) R (fun y => H (a, y))) +
        (rInt (-R) R (fun y => H (a, y)) - rInt (-R) R (fun y => H (a₀, y))) +
        -(impInt (fun y => H (a₀, y)) - rInt (-R) R (fun y => H (a₀, y))) := by ring
    rw [hrew]
    have h1 := abs_add_le
      ((impInt (fun y => H (a, y)) - rInt (-R) R (fun y => H (a, y))) +
       (rInt (-R) R (fun y => H (a, y)) - rInt (-R) R (fun y => H (a₀, y))))
      (-(impInt (fun y => H (a₀, y)) - rInt (-R) R (fun y => H (a₀, y))))
    have h2 := abs_add_le
      (impInt (fun y => H (a, y)) - rInt (-R) R (fun y => H (a, y)))
      (rInt (-R) R (fun y => H (a, y)) - rInt (-R) R (fun y => H (a₀, y)))
    rw [abs_neg] at h1; linarith
  linarith

/-- Uniform polynomial bound and parametric continuity of `gaussExpect q` simultaneously by induction on `q`. -/
lemma gaussExpect_param_continuous_and_bound : ∀ (q : ℕ) {α : Type*} [TopologicalSpace α]
    {H : α × (Fin q → ℝ) → ℝ}, Continuous H →
    (∀ a₀ : α, ∃ U ∈ 𝓝 a₀, ∃ C ≥ 0, ∃ m : ℕ,
      ∀ a ∈ U, ∀ g : Fin q → ℝ, |H (a, g)| ≤ C * (1 + ∑ i : Fin q, |g i| ^ m)) →
    Continuous (fun a => gaussExpect q (fun g => H (a, g))) ∧
    ∀ {a : α} {C : ℝ} {m : ℕ}, 0 ≤ C →
      (∀ g : Fin q → ℝ, |H (a, g)| ≤ C * (1 + ∑ i : Fin q, |g i| ^ m)) →
      |gaussExpect q (fun g => H (a, g))| ≤ C * (1 + gaussAbsMoment m) ^ q := by
  intro q
  induction q with
  | zero =>
    intro α _ H hH _
    refine ⟨hH.comp (continuous_id.prodMk continuous_const), fun {a C m} hC hbd => ?_⟩
    simp only [gaussExpect, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, mul_one, add_zero] at hbd ⊢
    exact hbd Fin.elim0
  | succ q ih =>
    intro α _ H hH hloc
    let G : (α × ℝ) × (Fin q → ℝ) → ℝ := fun p => H (p.1.1, Fin.cons p.1.2 p.2)
    have hGc : Continuous G := by
      refine hH.comp ((continuous_fst.comp continuous_fst).prodMk ?_)
      refine continuous_pi fun i => ?_
      refine Fin.cases (continuous_snd.comp continuous_fst) (fun j => (continuous_apply j).comp continuous_snd) i
    have hGloc : ∀ p₀ : α × ℝ, ∃ W ∈ 𝓝 p₀, ∃ C ≥ 0, ∃ m : ℕ,
        ∀ p ∈ W, ∀ v : Fin q → ℝ, |G (p, v)| ≤ C * (1 + ∑ i : Fin q, |v i| ^ m) := by
      intro ⟨a₀, y₀⟩
      obtain ⟨U, hU, C, hC, m, hbd⟩ := hloc a₀
      refine ⟨U ×ˢ Set.Ioo (y₀ - 1) (y₀ + 1), prod_mem_nhds hU (Ioo_mem_nhds (by linarith) (by linarith)),
        C * (1 + (|y₀| + 1) ^ m), by positivity, m, fun ⟨a, y⟩ ⟨haU, hy⟩ v => ?_⟩
      dsimp only [G]
      have hy_abs : |y| ≤ |y₀| + 1 := by
        rw [abs_le]; constructor <;> linarith [hy.1, hy.2, neg_abs_le y₀, le_abs_self y₀]
      have hy_pow : |y| ^ m ≤ (|y₀| + 1) ^ m := pow_le_pow_left₀ (abs_nonneg y) hy_abs m
      have hsum : ∑ i : Fin (q + 1), |(Fin.cons y v : Fin (q + 1) → ℝ) i| ^ m =
          |y| ^ m + ∑ j : Fin q, |v j| ^ m := by
        rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
      have h0 := hbd a haU (Fin.cons y v)
      rw [hsum] at h0
      have h1 : 1 + (|y| ^ m + ∑ j : Fin q, |v j| ^ m) ≤
          (1 + (|y₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by
        have hnn : 0 ≤ ∑ j : Fin q, |v j| ^ m := Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
        nlinarith [pow_nonneg (show 0 ≤ |y₀| + 1 by positivity) m]
      calc |H (a, Fin.cons y v)| ≤ C * (1 + (|y| ^ m + ∑ j : Fin q, |v j| ^ m)) := h0
        _ ≤ C * ((1 + (|y₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m)) :=
            mul_le_mul_of_nonneg_left h1 hC
        _ = C * (1 + (|y₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by ring
    obtain ⟨hF_cont, hF_bd⟩ := ih (α := α × ℝ) hGc hGloc
    have hinner_bd : ∀ {a : α} {C : ℝ} {m : ℕ}, 0 ≤ C →
        (∀ g : Fin (q + 1) → ℝ, |H (a, g)| ≤ C * (1 + ∑ i : Fin (q + 1), |g i| ^ m)) →
        ∀ x : ℝ, |gaussExpect q (fun v => H (a, Fin.cons x v))| ≤
          (C * (1 + gaussAbsMoment m) ^ q) * (1 + |x| ^ m) := by
      intro a C m hC hbd x
      have hslice : ∀ v : Fin q → ℝ,
          |G ((a, x), v)| ≤ (C * (1 + |x| ^ m)) * (1 + ∑ j : Fin q, |v j| ^ m) := by
        intro v
        dsimp only [G]
        have hsum : ∑ i : Fin (q + 1), |(Fin.cons x v : Fin (q + 1) → ℝ) i| ^ m =
            |x| ^ m + ∑ j : Fin q, |v j| ^ m := by
          rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
        have h0 := hbd (Fin.cons x v)
        rw [hsum] at h0
        have h1 : 1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m) ≤
            (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by
          have hnn : 0 ≤ ∑ j : Fin q, |v j| ^ m := Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
          nlinarith [pow_nonneg (abs_nonneg x) m]
        calc |H (a, Fin.cons x v)| ≤ C * (1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m)) := h0
          _ ≤ C * ((1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m)) := mul_le_mul_of_nonneg_left h1 hC
          _ = C * (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by ring
      have hres := hF_bd (a := (a, x)) (by positivity) hslice
      exact hres.trans_eq (by ring)
    constructor
    · -- Continuity of a ↦ gaussExpect (q+1) (H(a, ·))
      show Continuous (fun a => gaussZ⁻¹ * impInt (fun x => gaussExpect q (fun v => H (a, Fin.cons x v)) * gaussPdf x))
      refine continuous_const.mul (continuous_impInt_param_top
        (H := fun p : α × ℝ => gaussExpect q (fun v => H (p.1, Fin.cons p.2 v)) * gaussPdf p.2)
        (hF_cont.mul (continuous_gaussPdf.comp continuous_snd)) ?_)
      intro a₀
      obtain ⟨U, hU, C, hC, m, hbd⟩ := hloc a₀
      obtain ⟨K, hK, hKbd⟩ := gaussPdf_poly_tail m
      refine ⟨U, hU, C * (1 + gaussAbsMoment m) ^ q * K, by positivity [gaussAbsMoment_nonneg m], fun a haU x hx => ?_⟩
      rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
      have hx2 : 0 < x ^ 2 := by rw [← sq_abs]; positivity
      have hb := hinner_bd hC (hbd a haU) x
      calc |gaussExpect q (fun v => H (a, Fin.cons x v))| * gaussPdf x
          ≤ (C * (1 + gaussAbsMoment m) ^ q * (1 + |x| ^ m)) * gaussPdf x :=
            mul_le_mul_of_nonneg_right hb (gaussPdf_nonneg x)
        _ = (C * (1 + gaussAbsMoment m) ^ q) * ((1 + |x| ^ m) * gaussPdf x) := by ring
        _ ≤ (C * (1 + gaussAbsMoment m) ^ q) * (K / (1 + x ^ 2)) :=
            mul_le_mul_of_nonneg_left (hKbd x) (by positivity [gaussAbsMoment_nonneg m])
        _ = (C * (1 + gaussAbsMoment m) ^ q * K) / (1 + x ^ 2) := by ring
        _ ≤ (C * (1 + gaussAbsMoment m) ^ q * K) / x ^ 2 :=
            div_le_div_of_nonneg_left (by positivity [gaussAbsMoment_nonneg m]) hx2 (by linarith)
    · -- Quantitative polynomial bound
      intro a C m hC hbd
      set D : ℝ := C * (1 + gaussAbsMoment m) ^ q
      have hD : 0 ≤ D := by positivity [gaussAbsMoment_nonneg m]
      have hfc : Continuous (fun x => gaussExpect q (fun v => H (a, Fin.cons x v))) :=
        hF_cont.comp (continuous_const.prodMk continuous_id)
      have hf_imp : ImpIntegrable (fun x => gaussExpect q (fun v => H (a, Fin.cons x v)) * gaussPdf x) :=
        impIntegrable_poly_gaussPdf hfc hD (hinner_bd hC hbd)
      have h1_imp : ImpIntegrable (fun x => (1 : ℝ) * gaussPdf x) := by
        simpa using (⟨gaussZ, hasImpInt_gaussPdf⟩ : ImpIntegrable gaussPdf)
      have h1m_imp : ImpIntegrable (fun x => (1 + |x| ^ m) * gaussPdf x) := by
        have h := hasImpInt_add (hasImpInt_impInt h1_imp) (hasImpInt_impInt (impIntegrable_abs_pow_gaussPdf m))
        refine ⟨_, hasImpInt_congr (fun x => by ring) h⟩
      have hdom_imp : ImpIntegrable (fun x => (D * (1 + |x| ^ m)) * gaussPdf x) := by
        have h := hasImpInt_const_mul D (hasImpInt_impInt h1m_imp)
        refine ⟨_, hasImpInt_congr (fun x => by ring) h⟩
      have hle := abs_gaussExpect1D_le hf_imp hdom_imp (hinner_bd hC hbd)
      have hdom_val : gaussExpect1D (fun x => D * (1 + |x| ^ m)) = D * (1 + gaussAbsMoment m) := by
        rw [gaussExpect1D_const_mul D h1m_imp, gaussExpect1D_add h1_imp (impIntegrable_abs_pow_gaussPdf m),
          gaussExpect1D_one]
        rfl
      rw [gaussExpect]
      calc |gaussExpect1D (fun x => gaussExpect q (fun v => H (a, Fin.cons x v)))|
          ≤ D * (1 + gaussAbsMoment m) := hle.trans_eq hdom_val
        _ = C * (1 + gaussAbsMoment m) ^ (q + 1) := by dsimp only [D]; rw [pow_succ]; ring

lemma continuous_gaussExpect_param {α : Type*} [TopologicalSpace α] (q : ℕ)
    {H : α × (Fin q → ℝ) → ℝ} (hH : Continuous H)
    (hloc : ∀ a₀ : α, ∃ U ∈ 𝓝 a₀, ∃ C ≥ 0, ∃ m : ℕ,
      ∀ a ∈ U, ∀ g : Fin q → ℝ, |H (a, g)| ≤ C * (1 + ∑ i : Fin q, |g i| ^ m)) :
    Continuous (fun a => gaussExpect q (fun g => H (a, g))) :=
  (gaussExpect_param_continuous_and_bound q hH hloc).1

lemma abs_gaussExpect_le_poly {q : ℕ} {h : (Fin q → ℝ) → ℝ} (hh : Continuous h)
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C) (hbd : ∀ g : Fin q → ℝ, |h g| ≤ C * (1 + ∑ i : Fin q, |g i| ^ m)) :
    |gaussExpect q h| ≤ C * (1 + gaussAbsMoment m) ^ q := by
  obtain ⟨_, hres⟩ := gaussExpect_param_continuous_and_bound q (α := Unit) (H := fun p => h p.2)
    (hh.comp continuous_snd) (fun _ => ⟨Set.univ, Filter.univ_mem, C, hC, m, fun _ _ g => hbd g⟩)
  exact hres (a := ()) hC hbd

lemma polyGrowth_cons_slice {q : ℕ} {h : (Fin (q + 1) → ℝ) → ℝ} (hh : PolyGrowth (q + 1) h) (x : ℝ) :
    PolyGrowth q (fun v => h (Fin.cons x v)) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  have hcons_c : Continuous (fun v : Fin q → ℝ => (Fin.cons x v : Fin (q + 1) → ℝ)) :=
    continuous_pi fun i =>
      Fin.cases (motive := fun k => Continuous fun v : Fin q → ℝ => (Fin.cons x v : Fin (q + 1) → ℝ) k)
        continuous_const (fun j => continuous_apply j) i
  refine ⟨hc.comp hcons_c, C * (1 + |x| ^ m), by positivity, m, fun v => ?_⟩
  have hsum : ∑ i : Fin (q + 1), |(Fin.cons x v : Fin (q + 1) → ℝ) i| ^ m =
      |x| ^ m + ∑ j : Fin q, |v j| ^ m := by
    rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
  have h0 := hbd (Fin.cons x v)
  rw [hsum] at h0
  have h1 : 1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m) ≤ (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by
    have hnn : 0 ≤ ∑ j : Fin q, |v j| ^ m := Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
    nlinarith [pow_nonneg (abs_nonneg x) m]
  calc |h (Fin.cons x v)| ≤ C * (1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m)) := h0
    _ ≤ C * ((1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m)) := mul_le_mul_of_nonneg_left h1 hC
    _ = C * (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by ring

lemma polyGrowth_impIntegrable_slice {q : ℕ} {h : (Fin (q + 1) → ℝ) → ℝ} (hh : PolyGrowth (q + 1) h) :
    ImpIntegrable (fun x => gaussExpect q (fun v => h (Fin.cons x v)) * gaussPdf x) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  have hGc : Continuous (fun p : ℝ × (Fin q → ℝ) => h (Fin.cons p.1 p.2)) :=
    hc.comp (continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i)
  have hGloc : ∀ x₀ : ℝ, ∃ U ∈ 𝓝 x₀, ∃ D ≥ 0, ∃ k : ℕ,
      ∀ x ∈ U, ∀ v : Fin q → ℝ, |h (Fin.cons x v)| ≤ D * (1 + ∑ j : Fin q, |v j| ^ k) := by
    intro x₀
    refine ⟨Set.Ioo (x₀ - 1) (x₀ + 1), Ioo_mem_nhds (by linarith) (by linarith),
      C * (1 + (|x₀| + 1) ^ m), by positivity, m, fun x hx v => ?_⟩
    have hx_abs : |x| ≤ |x₀| + 1 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le x₀, le_abs_self x₀]
    have hx_pow : |x| ^ m ≤ (|x₀| + 1) ^ m := pow_le_pow_left₀ (abs_nonneg x) hx_abs m
    have hsum : ∑ i : Fin (q + 1), |(Fin.cons x v : Fin (q + 1) → ℝ) i| ^ m =
        |x| ^ m + ∑ j : Fin q, |v j| ^ m := by
      rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
    have h0 := hbd (Fin.cons x v)
    rw [hsum] at h0
    have h1 : 1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m) ≤
        (1 + (|x₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by
      have hnn : 0 ≤ ∑ j : Fin q, |v j| ^ m := Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
      nlinarith [pow_nonneg (show 0 ≤ |x₀| + 1 by positivity) m]
    calc |h (Fin.cons x v)| ≤ C * (1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m)) := h0
      _ ≤ C * ((1 + (|x₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m)) := mul_le_mul_of_nonneg_left h1 hC
      _ = C * (1 + (|x₀| + 1) ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by ring
  have hfc := continuous_gaussExpect_param q hGc hGloc
  refine impIntegrable_poly_gaussPdf hfc (C := C * (1 + gaussAbsMoment m) ^ q) (m := m)
    (by positivity [gaussAbsMoment_nonneg m]) fun x => ?_
  have hsc := polyGrowth_cons_slice ⟨hc, C, hC, m, hbd⟩ x
  have hbd_x : ∀ v : Fin q → ℝ, |h (Fin.cons x v)| ≤ (C * (1 + |x| ^ m)) * (1 + ∑ j : Fin q, |v j| ^ m) := by
    intro v
    have hsum : ∑ i : Fin (q + 1), |(Fin.cons x v : Fin (q + 1) → ℝ) i| ^ m =
        |x| ^ m + ∑ j : Fin q, |v j| ^ m := by
      rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]
    have h0 := hbd (Fin.cons x v); rw [hsum] at h0
    have h1 : 1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m) ≤ (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by
      have hnn : 0 ≤ ∑ j : Fin q, |v j| ^ m := Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
      nlinarith [pow_nonneg (abs_nonneg x) m]
    calc |h (Fin.cons x v)| ≤ C * (1 + (|x| ^ m + ∑ j : Fin q, |v j| ^ m)) := h0
      _ ≤ C * ((1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m)) := mul_le_mul_of_nonneg_left h1 hC
      _ = C * (1 + |x| ^ m) * (1 + ∑ j : Fin q, |v j| ^ m) := by ring
  exact (abs_gaussExpect_le_poly hsc.1 (by positivity) hbd_x).trans_eq (by ring)

/-! #### Closure properties of `PolyGrowth` -/

lemma polyGrowth_of_bounded {q : ℕ} {h : (Fin q → ℝ) → ℝ} (hc : Continuous h) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ g, |h g| ≤ M) : PolyGrowth q h :=
  ⟨hc, M, hM, 0, fun g => by
    have hnn : (0 : ℝ) ≤ ∑ _i : Fin q, (1 : ℝ) := Finset.sum_nonneg fun _ _ => zero_le_one
    simp only [pow_zero]; nlinarith [hbd g]⟩

lemma polyGrowth_const {q : ℕ} (c : ℝ) : PolyGrowth q (fun _ => c) :=
  polyGrowth_of_bounded continuous_const (abs_nonneg c) (fun _ => le_rfl)

lemma polyGrowth_coord {q : ℕ} (i : Fin q) : PolyGrowth q (fun g => g i) :=
  ⟨continuous_apply i, 1, zero_le_one, 1, fun g => by
    rw [one_mul]
    have hle : |g i| ≤ ∑ j : Fin q, |g j| :=
      Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg (g j)) (Finset.mem_univ i)
    simp only [pow_one]; linarith⟩

lemma polyGrowth_neg {q : ℕ} {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    PolyGrowth q (fun g => -h g) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  exact ⟨hc.neg, C, hC, m, fun g => by rw [abs_neg]; exact hbd g⟩

lemma polyGrowth_const_mul {q : ℕ} (a : ℝ) {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    PolyGrowth q (fun g => a * h g) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  refine ⟨continuous_const.mul hc, |a| * C, by positivity, m, fun g => ?_⟩
  rw [abs_mul]
  calc |a| * |h g| ≤ |a| * (C * (1 + ∑ i : Fin q, |g i| ^ m)) := mul_le_mul_of_nonneg_left (hbd g) (abs_nonneg a)
    _ = |a| * C * (1 + ∑ i : Fin q, |g i| ^ m) := by ring

lemma polyGrowth_abs {q : ℕ} {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    PolyGrowth q (fun g => |h g|) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  exact ⟨continuous_abs.comp hc, C, hC, m, fun g => by rw [abs_abs]; exact hbd g⟩

private lemma pow_le_one_add_pow_of_le {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (hmn : m ≤ n) :
    x ^ m ≤ 1 + x ^ n := by
  by_cases h1 : x ≤ 1
  · linarith [pow_le_one₀ hx h1 (n := m), pow_nonneg hx n]
  · push_neg at h1
    linarith [pow_le_pow_right₀ h1.le hmn]

lemma polyGrowth_add {q : ℕ} {h₁ h₂ : (Fin q → ℝ) → ℝ} (h1 : PolyGrowth q h₁) (h2 : PolyGrowth q h₂) :
    PolyGrowth q (fun g => h₁ g + h₂ g) := by
  rcases h1 with ⟨hc1, C1, hC1, m1, hbd1⟩
  rcases h2 with ⟨hc2, C2, hC2, m2, hbd2⟩
  set m := max m1 m2
  set C := (C1 + C2) * ((q : ℝ) + 1)
  refine ⟨hc1.add hc2, C, by positivity, m, fun g => ?_⟩
  have hle : ∀ k : ℕ, k ≤ m → 1 + ∑ i : Fin q, |g i| ^ k ≤ ((q : ℝ) + 1) * (1 + ∑ i : Fin q, |g i| ^ m) := by
    intro k hkm
    have hsum : ∑ i : Fin q, |g i| ^ k ≤ (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
      calc ∑ i : Fin q, |g i| ^ k ≤ ∑ i : Fin q, (1 + |g i| ^ m) :=
            Finset.sum_le_sum fun i _ => pow_le_one_add_pow_of_le (abs_nonneg _) hkm
        _ = (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hnn : 0 ≤ ∑ i : Fin q, |g i| ^ m := Finset.sum_nonneg fun i _ => pow_nonneg (abs_nonneg _) m
    have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith
  have b1 := (hbd1 g).trans (mul_le_mul_of_nonneg_left (hle m1 (le_max_left _ _)) hC1)
  have b2 := (hbd2 g).trans (mul_le_mul_of_nonneg_left (hle m2 (le_max_right _ _)) hC2)
  have htri := abs_add_le (h₁ g) (h₂ g)
  dsimp only [C]; linarith

lemma polyGrowth_sub {q : ℕ} {h₁ h₂ : (Fin q → ℝ) → ℝ} (h1 : PolyGrowth q h₁) (h2 : PolyGrowth q h₂) :
    PolyGrowth q (fun g => h₁ g - h₂ g) := by
  simpa [sub_eq_add_neg] using polyGrowth_add h1 (polyGrowth_neg h2)

lemma polyGrowth_mul {q : ℕ} {h₁ h₂ : (Fin q → ℝ) → ℝ} (h1 : PolyGrowth q h₁) (h2 : PolyGrowth q h₂) :
    PolyGrowth q (fun g => h₁ g * h₂ g) := by
  rcases h1 with ⟨hc1, C1, hC1, m1, hbd1⟩
  rcases h2 with ⟨hc2, C2, hC2, m2, hbd2⟩
  set m := m1 + m2
  set C := C1 * C2 * ((q : ℝ) + 2) ^ 2
  refine ⟨hc1.mul hc2, C, by positivity, m, fun g => ?_⟩
  rw [abs_mul]
  have hsum_le : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b), a ^ m1 * b ^ m2 ≤ a ^ m + b ^ m := by
    intro a b ha hb
    rcases le_total a b with h | h
    · have h1 : a ^ m1 ≤ b ^ m1 := pow_le_pow_left₀ ha h m1
      have h2 : a ^ m1 * b ^ m2 ≤ b ^ m1 * b ^ m2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hb m2)
      rw [← pow_add] at h2
      linarith [pow_nonneg ha m]
    · have h1 : b ^ m2 ≤ a ^ m2 := pow_le_pow_left₀ hb h m2
      have h2 : a ^ m1 * b ^ m2 ≤ a ^ m1 * a ^ m2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg ha m1)
      rw [← pow_add] at h2
      linarith [pow_nonneg hb m]
  have hprod : (1 + ∑ i : Fin q, |g i| ^ m1) * (1 + ∑ j : Fin q, |g j| ^ m2) ≤
      ((q : ℝ) + 2) ^ 2 * (1 + ∑ i : Fin q, |g i| ^ m) := by
    have hS1 : ∑ i : Fin q, |g i| ^ m1 ≤ (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
      calc ∑ i : Fin q, |g i| ^ m1 ≤ ∑ i : Fin q, (1 + |g i| ^ m) :=
            Finset.sum_le_sum fun i _ => pow_le_one_add_pow_of_le (abs_nonneg _) (by omega)
        _ = (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hS2 : ∑ j : Fin q, |g j| ^ m2 ≤ (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
      calc ∑ j : Fin q, |g j| ^ m2 ≤ ∑ j : Fin q, (1 + |g j| ^ m) :=
            Finset.sum_le_sum fun j _ => pow_le_one_add_pow_of_le (abs_nonneg _) (by omega)
        _ = (q : ℝ) + ∑ i : Fin q, |g i| ^ m := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hS12 : (∑ i : Fin q, |g i| ^ m1) * (∑ j : Fin q, |g j| ^ m2) ≤
        2 * (q : ℝ) * ∑ i : Fin q, |g i| ^ m := by
      rw [Finset.sum_mul]
      calc ∑ i : Fin q, |g i| ^ m1 * ∑ j : Fin q, |g j| ^ m2
          = ∑ i : Fin q, ∑ j : Fin q, |g i| ^ m1 * |g j| ^ m2 :=
            Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin q, ∑ j : Fin q, (|g i| ^ m + |g j| ^ m) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              hsum_le |g i| |g j| (abs_nonneg _) (abs_nonneg _)
        _ = 2 * (q : ℝ) * ∑ i : Fin q, |g i| ^ m := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
            ring
    have hnn : 0 ≤ ∑ i : Fin q, |g i| ^ m := Finset.sum_nonneg fun i _ => pow_nonneg (abs_nonneg _) m
    have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hexp1 : (1 + ∑ i : Fin q, |g i| ^ m1) * (1 + ∑ j : Fin q, |g j| ^ m2) =
        1 + (∑ i : Fin q, |g i| ^ m1) + (∑ j : Fin q, |g j| ^ m2) +
        (∑ i : Fin q, |g i| ^ m1) * (∑ j : Fin q, |g j| ^ m2) := by ring
    have hexp2 : ((q : ℝ) + 2) ^ 2 * (1 + ∑ i : Fin q, |g i| ^ m) =
        ((q : ℝ) ^ 2 + 4 * (q : ℝ) + 4) + ((q : ℝ) ^ 2 + 4 * (q : ℝ) + 4) * ∑ i : Fin q, |g i| ^ m := by ring
    rw [hexp1, hexp2]
    nlinarith [sq_nonneg (q : ℝ), mul_nonneg (sq_nonneg (q : ℝ)) hnn, mul_nonneg hq hnn]
  calc |h₁ g| * |h₂ g| ≤ (C1 * (1 + ∑ i : Fin q, |g i| ^ m1)) * (C2 * (1 + ∑ j : Fin q, |g j| ^ m2)) :=
        mul_le_mul (hbd1 g) (hbd2 g) (abs_nonneg _) (by positivity)
    _ = C1 * C2 * ((1 + ∑ i : Fin q, |g i| ^ m1) * (1 + ∑ j : Fin q, |g j| ^ m2)) := by ring
    _ ≤ C1 * C2 * (((q : ℝ) + 2) ^ 2 * (1 + ∑ i : Fin q, |g i| ^ m)) :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg hC1 hC2)
    _ = C * (1 + ∑ i : Fin q, |g i| ^ m) := by dsimp only [C]; ring

lemma polyGrowth_comp_mulVec {q r : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) {h : (Fin r → ℝ) → ℝ}
    (hh : PolyGrowth r h) : PolyGrowth q (fun g => h (A *ᵥ g)) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  have hAc : Continuous (fun g : Fin q → ℝ => A *ᵥ g) :=
    continuous_pi fun i => by
      change Continuous fun g : Fin q → ℝ => ∑ j : Fin q, A i j * g j
      exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)
  set M : ℝ := (∑ i : Fin r, ∑ j : Fin q, |A i j|) + 1
  have hM : 0 < M := by positivity
  refine ⟨hc.comp hAc, C * ((r : ℝ) * M ^ m + 1), by positivity, m, fun g => ?_⟩
  have hrow : ∀ i : Fin r, |(A *ᵥ g) i| ^ m ≤ M ^ m * (1 + ∑ j : Fin q, |g j| ^ m) := by
    intro i
    by_cases hq0 : q = 0
    · subst hq0
      have h0 : (A *ᵥ g) i = 0 := by simp [Matrix.mulVec, dotProduct]
      rw [h0, abs_zero]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [zero_pow hm0]; positivity
    · have hqpos : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
      -- Bound |(A *ᵥ g) i| ≤ M * max_j |g j|
      have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hq0⟩, Finset.mem_univ _⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin q => |g j|) hne
      have hlin : |(A *ᵥ g) i| ≤ M * |g j₀| := by
        calc |(A *ᵥ g) i| = |∑ j : Fin q, A i j * g j| := rfl
          _ ≤ ∑ j : Fin q, |A i j * g j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin q, |A i j| * |g j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
          _ ≤ ∑ j : Fin q, |A i j| * |g j₀| :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj₀ j (Finset.mem_univ j)) (abs_nonneg _)
          _ = (∑ j : Fin q, |A i j|) * |g j₀| := (Finset.sum_mul _ _ _).symm
          _ ≤ M * |g j₀| := by
              have hle : ∑ j : Fin q, |A i j| ≤ M := by
                have h1 : ∑ j : Fin q, |A i j| ≤ ∑ i' : Fin r, ∑ j : Fin q, |A i' j| :=
                  Finset.single_le_sum (f := fun i' => ∑ j : Fin q, |A i' j|)
                    (fun i' _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)
                dsimp only [M]; linarith
              exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      have hpow : |(A *ᵥ g) i| ^ m ≤ M ^ m * |g j₀| ^ m := by
        calc |(A *ᵥ g) i| ^ m ≤ (M * |g j₀|) ^ m := pow_le_pow_left₀ (abs_nonneg _) hlin m
          _ = M ^ m * |g j₀| ^ m := mul_pow _ _ _
      have hj_le : |g j₀| ^ m ≤ 1 + ∑ j : Fin q, |g j| ^ m := by
        have := Finset.single_le_sum (f := fun j : Fin q => |g j| ^ m)
          (fun j _ => pow_nonneg (abs_nonneg _) m) (Finset.mem_univ j₀)
        linarith
      exact hpow.trans (mul_le_mul_of_nonneg_left hj_le (pow_nonneg hM.le m))
  have hsum : 1 + ∑ i : Fin r, |(A *ᵥ g) i| ^ m ≤ ((r : ℝ) * M ^ m + 1) * (1 + ∑ j : Fin q, |g j| ^ m) := by
    have h1 : ∑ i : Fin r, |(A *ᵥ g) i| ^ m ≤ (r : ℝ) * (M ^ m * (1 + ∑ j : Fin q, |g j| ^ m)) := by
      calc ∑ i : Fin r, |(A *ᵥ g) i| ^ m ≤ ∑ _i : Fin r, (M ^ m * (1 + ∑ j : Fin q, |g j| ^ m)) :=
            Finset.sum_le_sum fun i _ => hrow i
        _ = (r : ℝ) * (M ^ m * (1 + ∑ j : Fin q, |g j| ^ m)) := by simp
    have hnn : 0 ≤ ∑ j : Fin q, |g j| ^ m := Finset.sum_nonneg fun j _ => pow_nonneg (abs_nonneg _) m
    nlinarith
  calc |h (A *ᵥ g)| ≤ C * (1 + ∑ i : Fin r, |(A *ᵥ g) i| ^ m) := hbd (A *ᵥ g)
    _ ≤ C * (((r : ℝ) * M ^ m + 1) * (1 + ∑ j : Fin q, |g j| ^ m)) := mul_le_mul_of_nonneg_left hsum hC
    _ = C * ((r : ℝ) * M ^ m + 1) * (1 + ∑ j : Fin q, |g j| ^ m) := by ring

/-! #### Basic algebraic and order properties of `gaussExpect` -/

lemma gaussExpect_congr : ∀ {q : ℕ} {h₁ h₂ : (Fin q → ℝ) → ℝ},
    (∀ g, h₁ g = h₂ g) → gaussExpect q h₁ = gaussExpect q h₂
  | 0, _, _, h => h Fin.elim0
  | _ + 1, _, _, h => gaussExpect1D_congr fun x => gaussExpect_congr fun v => h (Fin.cons x v)

lemma gaussExpect_const : ∀ (q : ℕ) (c : ℝ), gaussExpect q (fun _ => c) = c
  | 0, _ => rfl
  | q + 1, c => by
      simp only [gaussExpect, gaussExpect_const q c, gaussExpect1D_const]

lemma gaussExpect_add : ∀ {q : ℕ} {h₁ h₂ : (Fin q → ℝ) → ℝ},
    PolyGrowth q h₁ → PolyGrowth q h₂ →
    gaussExpect q (fun g => h₁ g + h₂ g) = gaussExpect q h₁ + gaussExpect q h₂
  | 0, _, _, _, _ => rfl
  | q + 1, h₁, h₂, hh1, hh2 => by
      simp only [gaussExpect]
      have hinner : ∀ x : ℝ, gaussExpect q (fun v => h₁ (Fin.cons x v) + h₂ (Fin.cons x v)) =
          gaussExpect q (fun v => h₁ (Fin.cons x v)) + gaussExpect q (fun v => h₂ (Fin.cons x v)) :=
        fun x => gaussExpect_add (polyGrowth_cons_slice hh1 x) (polyGrowth_cons_slice hh2 x)
      rw [gaussExpect1D_congr hinner]
      exact gaussExpect1D_add (polyGrowth_impIntegrable_slice hh1) (polyGrowth_impIntegrable_slice hh2)

lemma gaussExpect_sub {q : ℕ} {h₁ h₂ : (Fin q → ℝ) → ℝ}
    (hh1 : PolyGrowth q h₁) (hh2 : PolyGrowth q h₂) :
    gaussExpect q (fun g => h₁ g - h₂ g) = gaussExpect q h₁ - gaussExpect q h₂ := by
  have h1 : ∀ g, h₁ g - h₂ g = h₁ g + (-h₂ g) := fun g => sub_eq_add_neg _ _
  have hneg : gaussExpect q (fun g => -h₂ g) = -gaussExpect q h₂ := by
    have h0 : gaussExpect q (fun g => h₂ g + (-h₂ g)) = 0 := by
      rw [gaussExpect_congr (fun g => add_neg_cancel (h₂ g)), gaussExpect_const]
    rw [gaussExpect_add hh2 (polyGrowth_neg hh2)] at h0; linarith
  rw [gaussExpect_congr h1, gaussExpect_add hh1 (polyGrowth_neg hh2), hneg]; ring

lemma gaussExpect_const_mul : ∀ {q : ℕ} (a : ℝ) {h : (Fin q → ℝ) → ℝ},
    PolyGrowth q h → gaussExpect q (fun g => a * h g) = a * gaussExpect q h
  | 0, _, _, _ => rfl
  | q + 1, a, h, hh => by
      simp only [gaussExpect]
      have hinner : ∀ x : ℝ, gaussExpect q (fun v => a * h (Fin.cons x v)) =
          a * gaussExpect q (fun v => h (Fin.cons x v)) :=
        fun x => gaussExpect_const_mul a (polyGrowth_cons_slice hh x)
      rw [gaussExpect1D_congr hinner]
      exact gaussExpect1D_const_mul a (polyGrowth_impIntegrable_slice hh)

lemma gaussExpect_mono : ∀ {q : ℕ} {h₁ h₂ : (Fin q → ℝ) → ℝ},
    PolyGrowth q h₁ → PolyGrowth q h₂ → (∀ g, h₁ g ≤ h₂ g) →
    gaussExpect q h₁ ≤ gaussExpect q h₂
  | 0, _, _, _, _, hle => hle Fin.elim0
  | q + 1, h₁, h₂, hh1, hh2, hle => by
      simp only [gaussExpect]
      exact gaussExpect1D_mono (polyGrowth_impIntegrable_slice hh1) (polyGrowth_impIntegrable_slice hh2)
        fun x => gaussExpect_mono (polyGrowth_cons_slice hh1 x) (polyGrowth_cons_slice hh2 x)
          fun v => hle (Fin.cons x v)

lemma abs_gaussExpect_le {q : ℕ} {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    |gaussExpect q h| ≤ gaussExpect q (fun g => |h g|) := by
  rw [abs_le]
  constructor
  · have h1 := gaussExpect_mono (polyGrowth_neg (polyGrowth_abs hh)) hh (fun g => neg_abs_le (h g))
    have h2 : gaussExpect q (fun g => -|h g|) = -gaussExpect q (fun g => |h g|) := by
      have := gaussExpect_const_mul (-1) (polyGrowth_abs hh)
      simpa using this
    linarith
  · exact gaussExpect_mono hh (polyGrowth_abs hh) (fun g => le_abs_self (h g))

lemma polyGrowth_sum {q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin q → ℝ) → ℝ)
    (hf : ∀ i ∈ s, PolyGrowth q (f i)) : PolyGrowth q (fun g => ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyGrowth_const (q := q) 0
  | insert a s ha ih =>
    have hfa : PolyGrowth q (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : PolyGrowth q (fun g => ∑ i ∈ s, f i g) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hrew : (fun g => ∑ i ∈ insert a s, f i g) = fun g => f a g + ∑ i ∈ s, f i g := by
      ext g; exact Finset.sum_insert ha
    rw [hrew]
    exact polyGrowth_add hfa hfs

lemma gaussExpect_sum {q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin q → ℝ) → ℝ)
    (hf : ∀ i ∈ s, PolyGrowth q (f i)) :
    gaussExpect q (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, gaussExpect q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussExpect_const]
  | insert a s ha ih =>
    have hfa : PolyGrowth q (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : PolyGrowth q (fun g => ∑ i ∈ s, f i g) :=
      polyGrowth_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hrew : ∀ g, ∑ i ∈ insert a s, f i g = f a g + ∑ i ∈ s, f i g :=
      fun g => Finset.sum_insert ha
    rw [gaussExpect_congr hrew, gaussExpect_add hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Factoring an independent first coordinate out of `gaussExpect (q + 1)`. -/
lemma gaussExpect_mul_first {q : ℕ} {f : ℝ → ℝ} {h : (Fin q → ℝ) → ℝ}
    (hf : PolyGrowth 1 (fun v => f (v 0))) (hh : PolyGrowth q h) :
    gaussExpect (q + 1) (fun g => f (g 0) * h (Fin.tail g)) = gaussExpect1D f * gaussExpect q h := by
  simp only [gaussExpect, Fin.cons_zero, Fin.tail_cons]
  have hinner : ∀ x : ℝ, gaussExpect q (fun v => f x * h v) = f x * gaussExpect q h :=
    fun x => gaussExpect_const_mul (f x) hh
  rw [gaussExpect1D_congr hinner]
  rcases hf with ⟨hfc, C, hC, m, hbd⟩
  have hf1 : Continuous f := hfc.comp (continuous_pi fun _ => continuous_id)
  have hf_imp : ImpIntegrable (fun x => f x * gaussPdf x) :=
    impIntegrable_poly_gaussPdf hf1 hC (m := m) fun x => by
      have := hbd (fun _ => x); simpa using this
  have hrew : (fun x => f x * gaussExpect q h) = fun x => gaussExpect q h * f x := by ext x; ring
  rw [hrew, gaussExpect1D_const_mul (gaussExpect q h) hf_imp]; ring

/-- Expectation of a function depending only on the first coordinate `g 0`. -/
lemma gaussExpect_only_first {q : ℕ} {f : ℝ → ℝ}
    (hf : PolyGrowth 1 (fun v => f (v 0))) :
    gaussExpect (q + 1) (fun g => f (g 0)) = gaussExpect1D f := by
  have h := gaussExpect_mul_first (q := q) (h := fun _ => 1) hf (polyGrowth_const 1)
  simpa [gaussExpect_const] using h

/-! #### Coordinate Negations, Swaps, Givens Rotations, and Full `O(q)` Invariance -/

lemma gaussExpect_neg_coord : ∀ {q : ℕ} (i : Fin q) {h : (Fin q → ℝ) → ℝ},
    PolyGrowth q h → gaussExpect q (fun g => h (Function.update g i (-g i))) = gaussExpect q h
  | 0, i, _, _ => Fin.elim0 i
  | q + 1, i, h, hh => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [gaussExpect]
        have hrew : ∀ x : ℝ,
            gaussExpect q (fun v => h (Function.update (Fin.cons x v : Fin (q + 1) → ℝ) 0 (-((Fin.cons x v : Fin (q + 1) → ℝ) 0)))) =
            gaussExpect q (fun v => h (Fin.cons (-x) v)) := fun x =>
          gaussExpect_congr fun v => by
            congr 1; ext k
            refine Fin.cases ?_ (fun l => ?_) k
            · simp [Fin.cons_zero]
            · simp [Fin.cons_succ]
        rw [gaussExpect1D_congr hrew]
        exact gaussExpect1D_neg_arg (f := fun x => gaussExpect q (fun v => h (Fin.cons x v)))
          (polyGrowth_impIntegrable_slice hh)
      · simp only [gaussExpect]
        refine gaussExpect1D_congr fun x => ?_
        have hrew : ∀ v : Fin q → ℝ,
            h (Function.update (Fin.cons x v : Fin (q + 1) → ℝ) j.succ (-((Fin.cons x v : Fin (q + 1) → ℝ) j.succ))) =
              h (Fin.cons x (Function.update v j (-v j))) := fun v => by
          congr 1; ext k
          refine Fin.cases ?_ (fun l => ?_) k
          · simp [Function.update, Fin.cons_zero, (Fin.succ_ne_zero j).symm]
          · simp only [Fin.cons_succ]
            by_cases hlj : l = j
            · subst hlj; simp
            · have hne : l.succ ≠ j.succ := fun heq => hlj (Fin.succ_inj.mp heq)
              simp [Function.update, hlj, hne, Fin.cons_succ]
        rw [gaussExpect_congr hrew]
        exact gaussExpect_neg_coord j (polyGrowth_cons_slice hh x)

private lemma polyGrowth_two_slice {q : ℕ} {h : (Fin (q + 2) → ℝ) → ℝ} (hh : PolyGrowth (q + 2) h) :
    Continuous (fun p : ℝ × ℝ => gaussExpect q (fun v => h (Fin.cons p.1 (Fin.cons p.2 v)))) ∧
    ∃ C ≥ 0, ∃ m : ℕ, ∀ x y : ℝ,
      |gaussExpect q (fun v => h (Fin.cons x (Fin.cons y v)))| ≤ C * (1 + |x| ^ m) * (1 + |y| ^ m) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  let H : (ℝ × ℝ) × (Fin q → ℝ) → ℝ := fun p => h (Fin.cons p.1.1 (Fin.cons p.1.2 p.2))
  have hHc : Continuous H := by
    refine hc.comp (continuous_pi fun i => ?_)
    refine Fin.cases (continuous_fst.comp continuous_fst)
      (fun j => Fin.cases (continuous_snd.comp continuous_fst)
        (fun k => (continuous_apply k).comp continuous_snd) j) i
  have hsum_cons2 : ∀ (x y : ℝ) (v : Fin q → ℝ),
      ∑ i : Fin (q + 2), |(Fin.cons x (Fin.cons y v) : Fin (q + 2) → ℝ) i| ^ m =
        |x| ^ m + |y| ^ m + ∑ k : Fin q, |v k| ^ m := fun x y v => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ]; ring
  have hH_bd_xy : ∀ (x y : ℝ) (v : Fin q → ℝ),
      |H ((x, y), v)| ≤ (C * (1 + |x| ^ m) * (1 + |y| ^ m)) * (1 + ∑ k : Fin q, |v k| ^ m) := by
    intro x y v
    dsimp only [H]
    have h0 := hbd (Fin.cons x (Fin.cons y v))
    rw [hsum_cons2] at h0
    have hnn : 0 ≤ ∑ k : Fin q, |v k| ^ m := Finset.sum_nonneg fun k _ => pow_nonneg (abs_nonneg _) m
    have h1 : 1 + (|x| ^ m + |y| ^ m + ∑ k : Fin q, |v k| ^ m) ≤
        (1 + |x| ^ m) * (1 + |y| ^ m) * (1 + ∑ k : Fin q, |v k| ^ m) := by
      have hx := pow_nonneg (abs_nonneg x) m
      have hy := pow_nonneg (abs_nonneg y) m
      have hxy : 1 + |x| ^ m + |y| ^ m ≤ (1 + |x| ^ m) * (1 + |y| ^ m) := by nlinarith
      nlinarith
    calc |h (Fin.cons x (Fin.cons y v))| ≤ C * (1 + (|x| ^ m + |y| ^ m + ∑ k : Fin q, |v k| ^ m)) := h0
      _ ≤ C * ((1 + |x| ^ m) * (1 + |y| ^ m) * (1 + ∑ k : Fin q, |v k| ^ m)) :=
          mul_le_mul_of_nonneg_left h1 hC
      _ = C * (1 + |x| ^ m) * (1 + |y| ^ m) * (1 + ∑ k : Fin q, |v k| ^ m) := by ring
  have hHloc : ∀ p₀ : ℝ × ℝ, ∃ W ∈ 𝓝 p₀, ∃ D ≥ 0, ∃ k : ℕ,
      ∀ p ∈ W, ∀ v : Fin q → ℝ, |H (p, v)| ≤ D * (1 + ∑ j : Fin q, |v j| ^ k) := by
    intro ⟨x₀, y₀⟩
    refine ⟨Set.Ioo (x₀ - 1) (x₀ + 1) ×ˢ Set.Ioo (y₀ - 1) (y₀ + 1),
      prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds (by linarith) (by linarith)),
      C * (1 + (|x₀| + 1) ^ m) * (1 + (|y₀| + 1) ^ m), by positivity, m, fun ⟨x, y⟩ ⟨hx, hy⟩ v => ?_⟩
    have hx_pow : |x| ^ m ≤ (|x₀| + 1) ^ m := pow_le_pow_left₀ (abs_nonneg x)
      (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, neg_abs_le x₀, le_abs_self x₀]) m
    have hy_pow : |y| ^ m ≤ (|y₀| + 1) ^ m := pow_le_pow_left₀ (abs_nonneg y)
      (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2, neg_abs_le y₀, le_abs_self y₀]) m
    have hnn : 0 ≤ 1 + ∑ k : Fin q, |v k| ^ m := by
      have h0 : 0 ≤ ∑ k : Fin q, |v k| ^ m := Finset.sum_nonneg fun k _ => pow_nonneg (abs_nonneg (v k)) m
      linarith
    calc |H ((x, y), v)| ≤ (C * (1 + |x| ^ m) * (1 + |y| ^ m)) * (1 + ∑ k : Fin q, |v k| ^ m) := hH_bd_xy x y v
      _ ≤ (C * (1 + (|x₀| + 1) ^ m) * (1 + (|y₀| + 1) ^ m)) * (1 + ∑ k : Fin q, |v k| ^ m) := by
          have h1 : (1 + |x| ^ m) * (1 + |y| ^ m) ≤ (1 + (|x₀| + 1) ^ m) * (1 + (|y₀| + 1) ^ m) :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          have h2 : C * (1 + |x| ^ m) * (1 + |y| ^ m) ≤ C * (1 + (|x₀| + 1) ^ m) * (1 + (|y₀| + 1) ^ m) := by
            have := mul_le_mul_of_nonneg_left h1 hC; linarith
          exact mul_le_mul_of_nonneg_right h2 hnn
  obtain ⟨hcont, hbound⟩ := gaussExpect_param_continuous_and_bound q hHc hHloc
  refine ⟨hcont, C * (1 + gaussAbsMoment m) ^ q, by positivity [gaussAbsMoment_nonneg m], m, fun x y => ?_⟩
  exact (hbound (a := (x, y)) (by positivity) (hH_bd_xy x y)).trans_eq (by ring)

lemma gaussExpect_swap_zero_one {q : ℕ} {h : (Fin (q + 2) → ℝ) → ℝ} (hh : PolyGrowth (q + 2) h) :
    gaussExpect (q + 2) (fun g => h (g ∘ Equiv.swap (0 : Fin (q + 2)) 1)) = gaussExpect (q + 2) h := by
  obtain ⟨hFc, C, hC, m, hFbd⟩ := polyGrowth_two_slice hh
  have hmatch : ∀ x y : ℝ,
      gaussExpect q (fun v => h ((Fin.cons x (Fin.cons y v)) ∘ Equiv.swap (0 : Fin (q + 2)) 1)) =
        gaussExpect q (fun v => h (Fin.cons y (Fin.cons x v))) := fun x y =>
    gaussExpect_congr fun v => by
      congr 1; ext k
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) k
      · simp [Function.comp, Equiv.swap_apply_left]
      · simp [Function.comp, Equiv.swap_apply_right]
      · have h0 : l.succ.succ ≠ (0 : Fin (q + 2)) := Fin.succ_ne_zero _
        have h1 : l.succ.succ ≠ (1 : Fin (q + 2)) := fun heq => by
          have := congrArg Fin.val heq; simp at this
        simp [Function.comp, Equiv.swap_apply_of_ne_of_ne h0 h1]
  simp only [gaussExpect]
  rw [gaussExpect1D_congr fun x => gaussExpect1D_congr fun y => hmatch x y]
  have hsw := gaussExpect1D_swap_of_poly (H := fun p => gaussExpect q (fun v => h (Fin.cons p.2 (Fin.cons p.1 v))))
    (hFc.comp continuous_swap) hC (fun x y => (hFbd y x).trans_eq (by ring))
  exact hsw

lemma polyGrowth_comp_perm {q : ℕ} (σ : Equiv.Perm (Fin q)) {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    PolyGrowth q (fun g => h (g ∘ σ)) := by
  rcases hh with ⟨hc, C, hC, m, hbd⟩
  refine ⟨hc.comp (continuous_pi fun i => continuous_apply (σ i)), C, hC, m, fun g => ?_⟩
  have h0 := hbd (g ∘ σ)
  have hsum : ∑ i : Fin q, |(g ∘ σ) i| ^ m = ∑ i : Fin q, |g i| ^ m :=
    Equiv.sum_comp σ (fun i => |g i| ^ m)
  rwa [hsum] at h0

lemma gaussExpect_swap_zero : ∀ {q : ℕ} (j : Fin (q + 1)) {h : (Fin (q + 1) → ℝ) → ℝ},
    PolyGrowth (q + 1) h →
    gaussExpect (q + 1) (fun g => h (g ∘ Equiv.swap 0 j)) = gaussExpect (q + 1) h := by
  intro q
  induction q with
  | zero =>
    intro j h _
    have hj : j = 0 := Fin.eq_zero j
    subst hj
    exact gaussExpect_congr fun g => by simp
  | succ q ih =>
    intro j h hh
    refine Fin.cases ?_ (fun j' => ?_) j
    · exact gaussExpect_congr fun g => by simp
    · refine Fin.cases ?_ (fun k => ?_) j'
      · exact gaussExpect_swap_zero_one hh
      · set j0 : Fin (q + 2) := k.succ.succ
        have h01 : (0 : Fin (q + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
        have hj0_ne0 : j0 ≠ 0 := Fin.succ_ne_zero _
        have hj0_ne1 : j0 ≠ 1 := fun heq => by have := congrArg Fin.val heq; simp [j0] at this
        have hcomp : ∀ g : Fin (q + 2) → ℝ,
            g ∘ Equiv.swap 0 j0 =
              ((g ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1 := fun g => by
          ext i; simp only [Function.comp_apply]
          by_cases h0 : i = 0
          · subst h0
            simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj0_ne0 hj0_ne1]
          · by_cases h1 : i = 1
            · subst h1
              rw [Equiv.swap_apply_of_ne_of_ne h01.symm hj0_ne1.symm, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne h01 hj0_ne0.symm, Equiv.swap_apply_left]
            · by_cases hj : i = j0
              · subst hj
                simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj0_ne0 hj0_ne1]
              · simp [Equiv.swap_apply_of_ne_of_ne h0 hj, Equiv.swap_apply_of_ne_of_ne h0 h1,
                  Equiv.swap_apply_of_ne_of_ne h1 hj]
        have h1 : PolyGrowth (q + 2) (fun g => h ((g ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1)) :=
          polyGrowth_comp_perm (Equiv.swap 1 j0) (polyGrowth_comp_perm (Equiv.swap 0 1) hh)
        have h2 : PolyGrowth (q + 2) (fun g => h (g ∘ Equiv.swap 0 1)) :=
          polyGrowth_comp_perm (Equiv.swap 0 1) hh
        calc gaussExpect (q + 2) (fun g => h (g ∘ Equiv.swap 0 j0))
            = gaussExpect (q + 2) (fun g => h (((g ∘ Equiv.swap 0 1) ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1)) :=
              gaussExpect_congr fun g => by rw [hcomp g]
          _ = gaussExpect (q + 2) (fun g => h ((g ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1)) :=
              gaussExpect_swap_zero_one (h := fun g => h ((g ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1)) h1
          _ = gaussExpect (q + 2) (fun g => h (g ∘ Equiv.swap 0 1)) := by
              change gaussExpect1D (fun x => gaussExpect (q + 1) (fun v => h (((Fin.cons x v) ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1))) =
                gaussExpect1D (fun x => gaussExpect (q + 1) (fun v => h ((Fin.cons x v) ∘ Equiv.swap 0 1)))
              refine gaussExpect1D_congr fun x => ?_
              have htail : ∀ v : Fin (q + 1) → ℝ,
                  (Fin.cons x v) ∘ Equiv.swap 1 j0 = Fin.cons x (v ∘ Equiv.swap 0 k.succ) := fun v => by
                ext i
                refine Fin.cases ?_ (fun l => ?_) i
                · simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h01 hj0_ne0.symm]
                · simp only [Function.comp_apply, Fin.cons_succ]
                  by_cases hl0 : l = 0
                  · subst hl0; simp [j0, Equiv.swap_apply_left]
                  · by_cases hlk : l = k.succ
                    · subst hlk; simp [j0, Equiv.swap_apply_right]
                    · have hne1 : l.succ ≠ (1 : Fin (q + 2)) := fun heq => hl0 (Fin.succ_inj.mp heq)
                      have hnej : l.succ ≠ j0 := fun heq => hlk (Fin.succ_inj.mp heq)
                      simp [Equiv.swap_apply_of_ne_of_ne hne1 hnej, Equiv.swap_apply_of_ne_of_ne hl0 hlk]
              have hrew : ∀ v : Fin (q + 1) → ℝ,
                  h (((Fin.cons x v) ∘ Equiv.swap 1 j0) ∘ Equiv.swap 0 1) =
                    h ((Fin.cons x (v ∘ Equiv.swap 0 k.succ)) ∘ Equiv.swap 0 1) := fun v => by rw [htail v]
              rw [gaussExpect_congr hrew]
              exact ih k.succ (h := fun v => h ((Fin.cons x v) ∘ Equiv.swap 0 1)) (polyGrowth_cons_slice h2 x)
          _ = gaussExpect (q + 2) h := gaussExpect_swap_zero_one hh

lemma gaussExpect_swap {q : ℕ} (i j : Fin q) {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    gaussExpect q (fun g => h (g ∘ Equiv.swap i j)) = gaussExpect q h := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ q =>
    by_cases hij : i = j
    · subst hij; exact gaussExpect_congr fun g => by simp
    by_cases hi0 : i = 0
    · subst hi0; exact gaussExpect_swap_zero j hh
    by_cases hj0 : j = 0
    · subst hj0; rw [Equiv.swap_comm]; exact gaussExpect_swap_zero i hh
    have hcomp : ∀ g : Fin (q + 1) → ℝ,
        g ∘ Equiv.swap i j = ((g ∘ Equiv.swap 0 i) ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 i := fun g => by
      ext k; simp only [Function.comp_apply]
      by_cases hk0 : k = 0
      · subst hk0
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi0) (Ne.symm hj0), Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hi0 hij, Equiv.swap_apply_right]
      · by_cases hki : k = i
        · subst hki; simp [Equiv.swap_apply_right, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hj0 (Ne.symm hij)]
        · by_cases hkj : k = j
          · subst hkj; simp [Equiv.swap_apply_right, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hj0 (Ne.symm hij)]
          · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne hk0 hki,
              Equiv.swap_apply_of_ne_of_ne hk0 hkj]
    have h1 : PolyGrowth (q + 1) (fun g => h ((g ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 i)) :=
      polyGrowth_comp_perm (Equiv.swap 0 j) (polyGrowth_comp_perm (Equiv.swap 0 i) hh)
    have h2 : PolyGrowth (q + 1) (fun g => h (g ∘ Equiv.swap 0 i)) :=
      polyGrowth_comp_perm (Equiv.swap 0 i) hh
    calc gaussExpect (q + 1) (fun g => h (g ∘ Equiv.swap i j))
        = gaussExpect (q + 1) (fun g => h (((g ∘ Equiv.swap 0 i) ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 i)) :=
          gaussExpect_congr fun g => by rw [hcomp g]
      _ = gaussExpect (q + 1) (fun g => h ((g ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 i)) :=
          gaussExpect_swap_zero i (h := fun g => h ((g ∘ Equiv.swap 0 j) ∘ Equiv.swap 0 i)) h1
      _ = gaussExpect (q + 1) (fun g => h (g ∘ Equiv.swap 0 i)) :=
          gaussExpect_swap_zero j (h := fun g => h (g ∘ Equiv.swap 0 i)) h2
      _ = gaussExpect (q + 1) h := gaussExpect_swap_zero i hh

/-- 2D Givens rotation matrix in the `(i, j)` plane (`i ≠ j`) with `c^2 + s^2 = 1`. -/
def givensMat {q : ℕ} (i j : Fin q) (c s : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun r col =>
    if r = i then
      if col = i then c else if col = j then -s else 0
    else if r = j then
      if col = i then s else if col = j then c else 0
    else if r = col then 1 else 0

lemma givensMat_mulVec {q : ℕ} {i j : Fin q} (hij : i ≠ j) (c s : ℝ) (g : Fin q → ℝ) (r : Fin q) :
    (givensMat i j c s *ᵥ g) r =
      if r = i then c * g i - s * g j
      else if r = j then s * g i + c * g j
      else g r := by
  simp only [Matrix.mulVec, dotProduct, givensMat]
  by_cases hri : r = i
  · subst hri; simp only [ite_true]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∑ col ∈ (Finset.univ.erase r).erase j,
        (if col = r then c else if col = j then -s else 0) * g col = 0 :=
      Finset.sum_eq_zero fun col hcol => by
        have h1 : col ≠ j := (Finset.mem_erase.mp hcol).1
        have h2 : col ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).1
        simp [h1, h2]
    rw [hrest]; simp [hij.symm]; ring
  · simp only [if_neg hri]
    by_cases hrj : r = j
    · subst hrj; simp only [ite_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ r⟩)]
      have hrest : ∑ col ∈ (Finset.univ.erase i).erase r,
          (if col = i then s else if col = r then c else 0) * g col = 0 :=
        Finset.sum_eq_zero fun col hcol => by
          have h1 : col ≠ r := (Finset.mem_erase.mp hcol).1
          have h2 : col ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).1
          simp [h1, h2]
      rw [hrest]; simp [hij.symm]
    · simp only [if_neg hrj]
      rw [Finset.sum_eq_single r (fun col _ hne => by simp [hne.symm]) (fun h => absurd (Finset.mem_univ r) h)]
      simp

lemma givensMat_transpose {q : ℕ} {i j : Fin q} (hij : i ≠ j) (c s : ℝ) :
    (givensMat i j c s)ᵀ = givensMat i j c (-s) := by
  ext r col
  simp only [Matrix.transpose_apply, givensMat]
  by_cases hri : r = i <;> by_cases hrj : r = j <;> by_cases hci : col = i <;> by_cases hcj : col = j
  all_goals try (subst_vars; exact absurd rfl hij)
  all_goals simp [hri, hrj, hci, hcj, hij.symm, eq_comm]

lemma givensMat_orth {q : ℕ} {i j : Fin q} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (givensMat i j c s)ᵀ * givensMat i j c s = 1 := by
  ext r col
  rw [givensMat_transpose hij, Matrix.one_apply]
  have hcol : ∀ (M : Matrix (Fin q) (Fin q) ℝ), M r col = (M *ᵥ Pi.single col 1) r := fun M => by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol (givensMat i j c (-s) * givensMat i j c s),
    ← Matrix.mulVec_mulVec, givensMat_mulVec hij, givensMat_mulVec hij,
    givensMat_mulVec hij, givensMat_mulVec hij]
  simp only [Pi.single_apply, if_true, if_neg hij, if_neg hij.symm]
  by_cases hri : r = i <;> by_cases hrj : r = j <;> by_cases hci : col = i <;> by_cases hcj : col = j
  · exact absurd (hri.symm.trans hrj) hij
  · exact absurd (hri.symm.trans hrj) hij
  · exact absurd (hri.symm.trans hrj) hij
  · exact absurd (hri.symm.trans hrj) hij
  · exact absurd (hci.symm.trans hcj) hij
  · subst hri; subst hci; simp only [ite_true, hij, ite_false]; linear_combination hcs
  · subst hri; subst hcj; simp only [ite_true, hij, ite_false]; ring
  · subst hri; simp only [ite_true, Ne.symm hci, Ne.symm hcj, ite_false]; ring
  · exact absurd (hci.symm.trans hcj) hij
  · subst hrj; subst hci; simp only [ite_true, hij.symm, ite_false]; ring
  · subst hrj; subst hcj; simp only [ite_true, hij.symm, ite_false]; linear_combination hcs
  · subst hrj; simp only [ite_true, hij.symm, Ne.symm hci, Ne.symm hcj, ite_false]; ring
  · exact absurd (hci.symm.trans hcj) hij
  · subst hci; simp only [hri, hrj, ite_false]
  · subst hcj; simp only [hri, hrj, ite_false]
  · simp only [hri, hrj, ite_false]

lemma gaussExpect_givens_zero_one {q : ℕ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {h : (Fin (q + 2) → ℝ) → ℝ} (hh : PolyGrowth (q + 2) h) :
    gaussExpect (q + 2) (fun g => h (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ g)) = gaussExpect (q + 2) h := by
  obtain ⟨hFc, C, hC, m, hFbd⟩ := polyGrowth_two_slice hh
  have h01 : (0 : Fin (q + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
  have hmatch : ∀ x y : ℝ,
      gaussExpect q (fun v => h (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ Fin.cons x (Fin.cons y v))) =
        gaussExpect q (fun v => h (Fin.cons (c * x - s * y) (Fin.cons (s * x + c * y) v))) := fun x y =>
    gaussExpect_congr fun v => by
      congr 1; ext k
      rw [givensMat_mulVec h01]
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) k
      · simp
      · simp [h01.symm]
      · have h0 : l.succ.succ ≠ (0 : Fin (q + 2)) := Fin.succ_ne_zero _
        have h1 : l.succ.succ ≠ (1 : Fin (q + 2)) := fun heq => by have := congrArg Fin.val heq; simp at this
        simp [h0, h1]
  simp only [gaussExpect]
  rw [gaussExpect1D_congr fun x => gaussExpect1D_congr fun y => hmatch x y]
  exact gaussExpect2D_givens (H := fun p => gaussExpect q (fun v => h (Fin.cons p.1 (Fin.cons p.2 v))))
    hFc hC hFbd hcs

lemma gaussExpect_givens {q : ℕ} {i j : Fin q} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {h : (Fin q → ℝ) → ℝ} (hh : PolyGrowth q h) :
    gaussExpect q (fun g => h (givensMat i j c s *ᵥ g)) = gaussExpect q h := by
  match q with
  | 0 => exact Fin.elim0 i
  | 1 => exact absurd (Subsingleton.elim i j) hij
  | q + 2 =>
    have h01 : (0 : Fin (q + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
    set τ₁ : Equiv.Perm (Fin (q + 2)) := Equiv.swap 0 i
    set j' : Fin (q + 2) := τ₁ j
    have hj'_ne0 : j' ≠ 0 := by
      intro h0
      have : j = τ₁ 0 := by rw [← h0]; simp [j', τ₁]
      simp [τ₁] at this; exact hij this.symm
    set τ₂ : Equiv.Perm (Fin (q + 2)) := Equiv.swap 1 j'
    have hσ0 : τ₁ (τ₂ 0) = i := by
      rw [Equiv.swap_apply_of_ne_of_ne h01 hj'_ne0.symm]
      exact Equiv.swap_apply_left 0 i
    have hσ1 : τ₁ (τ₂ 1) = j := by
      rw [Equiv.swap_apply_left]; simp [j', τ₁]
    set σ : Equiv.Perm (Fin (q + 2)) := τ₂.trans τ₁
    have hσ_0 : σ 0 = i := hσ0
    have hσ_1 : σ 1 = j := hσ1
    have hconj : ∀ g : Fin (q + 2) → ℝ,
        givensMat i j c s *ᵥ g = (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ (g ∘ σ)) ∘ σ.symm := fun g => by
      ext r
      simp only [Function.comp_apply]
      rw [givensMat_mulVec hij, givensMat_mulVec h01]
      by_cases hri : r = i
      · rw [hri]
        have hsr : σ.symm i = 0 := σ.symm_apply_eq.mpr hσ_0.symm
        simp [hsr, hσ_0, hσ_1]
      · by_cases hrj : r = j
        · rw [hrj]
          have hsr : σ.symm j = 1 := σ.symm_apply_eq.mpr hσ_1.symm
          simp [hij.symm, hsr, hσ_0, hσ_1, h01.symm]
        · have hne0 : σ.symm r ≠ 0 := fun heq => hri (by rw [← hσ_0, ← heq, σ.apply_symm_apply])
          have hne1 : σ.symm r ≠ 1 := fun heq => hrj (by rw [← hσ_1, ← heq, σ.apply_symm_apply])
          simp [hri, hrj, hne0, hne1]
    have h_perm_inv : ∀ (f : (Fin (q + 2) → ℝ) → ℝ), PolyGrowth (q + 2) f →
        gaussExpect (q + 2) (fun g => f (g ∘ σ)) = gaussExpect (q + 2) f := fun f hf => by
      have h1 : ∀ g, f (g ∘ σ) = f ((g ∘ τ₁) ∘ τ₂) := fun g => rfl
      rw [gaussExpect_congr h1]
      calc gaussExpect (q + 2) (fun g => f ((g ∘ τ₁) ∘ τ₂))
          = gaussExpect (q + 2) (fun g => f (g ∘ τ₂)) :=
            gaussExpect_swap 0 i (h := fun g => f (g ∘ τ₂)) (polyGrowth_comp_perm τ₂ hf)
        _ = gaussExpect (q + 2) f := gaussExpect_swap 1 j' (h := f) hf
    have h_perm_symm : ∀ (f : (Fin (q + 2) → ℝ) → ℝ), PolyGrowth (q + 2) f →
        gaussExpect (q + 2) (fun g => f (g ∘ σ.symm)) = gaussExpect (q + 2) f := fun f hf => by
      have h := h_perm_inv (fun g => f (g ∘ σ.symm)) (polyGrowth_comp_perm σ.symm hf)
      have hid : ∀ g : Fin (q + 2) → ℝ, f ((g ∘ σ) ∘ σ.symm) = f g := fun g => by
        congr 1; ext k; simp
      dsimp only at h
      rw [gaussExpect_congr hid] at h
      exact h.symm
    let h' : (Fin (q + 2) → ℝ) → ℝ := fun g => h (g ∘ σ.symm)
    have hh' : PolyGrowth (q + 2) h' := polyGrowth_comp_perm σ.symm hh
    calc gaussExpect (q + 2) (fun g => h (givensMat i j c s *ᵥ g))
        = gaussExpect (q + 2) (fun g => h' (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ (g ∘ σ))) :=
          gaussExpect_congr fun g => by dsimp only [h']; rw [hconj g]
      _ = gaussExpect (q + 2) (fun g => h' (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ g)) :=
          h_perm_inv (fun g => h' (givensMat (0 : Fin (q + 2)) 1 c s *ᵥ g))
            (polyGrowth_comp_mulVec _ hh')
      _ = gaussExpect (q + 2) h' := gaussExpect_givens_zero_one hcs hh'
      _ = gaussExpect (q + 2) h := h_perm_symm h hh

/-- Build an orthogonal matrix `G` (product of Givens rotations and optional sign flip) mapping unit `u` to `e₀`
such that `gaussExpect` is invariant under `Gᵀ`. -/
private lemma exists_orth_to_e0_preserving_gaussExpect {q : ℕ} (u : Fin (q + 1) → ℝ) (hu : u ⬝ᵥ u = 1) :
    ∃ G : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ,
      Gᵀ * G = 1 ∧ G *ᵥ u = Pi.single 0 1 ∧
      ∀ h : (Fin (q + 1) → ℝ) → ℝ, PolyGrowth (q + 1) h →
        gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ g)) = gaussExpect (q + 1) h := by
  have hstep : ∀ k : ℕ, k ≤ q →
      ∃ G : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ,
        Gᵀ * G = 1 ∧
        (∀ j : Fin (q + 1), 1 ≤ j.1 → j.1 ≤ k → (G *ᵥ u) j = 0) ∧
        ∀ h : (Fin (q + 1) → ℝ) → ℝ, PolyGrowth (q + 1) h →
          gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ g)) = gaussExpect (q + 1) h := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, by simp, fun j hj1 hj0 => by omega, fun h _ => gaussExpect_congr fun g => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨G, hG_orth, hG_zero, hG_inv⟩ := ih (by omega)
      set j : Fin (q + 1) := ⟨k + 1, by omega⟩
      have h0j : (0 : Fin (q + 1)) ≠ j := Fin.ne_of_val_ne (by simp [j])
      set w : Fin (q + 1) → ℝ := G *ᵥ u
      set r : ℝ := Real.sqrt ((w 0) ^ 2 + (w j) ^ 2)
      by_cases hr : r = 0
      · have hsq0 : (w 0) ^ 2 + (w j) ^ 2 = 0 := by
          have hsq := Real.sq_sqrt (show 0 ≤ (w 0) ^ 2 + (w j) ^ 2 by positivity)
          dsimp only [r] at hr
          rw [hr] at hsq; linarith
        have hwj : w j = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w j)]
        refine ⟨G, hG_orth, fun j' hj'1 hj'k => ?_, hG_inv⟩
        by_cases heq : j'.1 = k + 1
        · have : j' = j := Fin.ext heq
          rw [this]; exact hwj
        · exact hG_zero j' hj'1 (by omega)
      · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
        set c : ℝ := w 0 / r
        set s : ℝ := w j / r
        have hcs : c ^ 2 + s ^ 2 = 1 := by
          dsimp only [c, s]
          have hrsq : r ^ 2 = (w 0) ^ 2 + (w j) ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [hr_pos.ne']; linarith
        set R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := givensMat 0 j c (-s)
        have hR_orth : Rᵀ * R = 1 := givensMat_orth h0j (by simpa [neg_sq] using hcs)
        refine ⟨R * G, ?_, ?_, ?_⟩
        · calc (R * G)ᵀ * (R * G) = Gᵀ * (Rᵀ * R) * G := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
            _ = Gᵀ * 1 * G := by rw [hR_orth]
            _ = Gᵀ * G := by rw [Matrix.mul_one]
            _ = 1 := hG_orth
        · intro j' hj'1 hj'k
          rw [← Matrix.mulVec_mulVec]
          change (R *ᵥ w) j' = 0
          rw [givensMat_mulVec h0j]
          have hj'0 : j' ≠ 0 := by intro h0; rw [h0] at hj'1; simp at hj'1
          simp only [if_neg hj'0]
          by_cases heq : j' = j
          · subst heq; simp only [ite_true]; dsimp only [c, s]; field_simp [hr_pos.ne']; ring
          · simp only [if_neg heq]
            have hne_val : j'.1 ≠ k + 1 := fun hv => heq (Fin.ext hv)
            exact hG_zero j' hj'1 (by omega)
        · intro h hh
          have hT : (R * G)ᵀ = Gᵀ * givensMat 0 j c s := by
            rw [Matrix.transpose_mul, givensMat_transpose h0j, neg_neg]
          rw [hT]
          have hrew : ∀ g, h ((Gᵀ * givensMat 0 j c s) *ᵥ g) = h (Gᵀ *ᵥ (givensMat 0 j c s *ᵥ g)) :=
            fun g => by rw [Matrix.mulVec_mulVec]
          rw [gaussExpect_congr hrew]
          calc gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ (givensMat 0 j c s *ᵥ g)))
              = gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ g)) :=
                gaussExpect_givens h0j hcs (h := fun g => h (Gᵀ *ᵥ g)) (polyGrowth_comp_mulVec Gᵀ hh)
            _ = gaussExpect (q + 1) h := hG_inv h hh
  obtain ⟨G, hG_orth, hG_zero, hG_inv⟩ := hstep q le_rfl
  set w : Fin (q + 1) → ℝ := G *ᵥ u
  have hw_zero : ∀ j : Fin (q + 1), j ≠ 0 → w j = 0 := fun j hj =>
    hG_zero j (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)) (Nat.lt_succ_iff.mp j.isLt)
  have hw_norm : w ⬝ᵥ w = 1 := by
    calc w ⬝ᵥ w = (G *ᵥ u) ⬝ᵥ (G *ᵥ u) := rfl
      _ = u ⬝ᵥ (Gᵀ *ᵥ (G *ᵥ u)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ = u ⬝ᵥ ((Gᵀ * G) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
      _ = u ⬝ᵥ u := by rw [hG_orth, Matrix.one_mulVec]
      _ = 1 := hu
  have hw0_sq : (w 0) ^ 2 = 1 := by
    have hsum : w ⬝ᵥ w = w 0 * w 0 := by
      unfold dotProduct
      rw [Finset.sum_eq_single (0 : Fin (q + 1)) (fun j _ hj => by rw [hw_zero j hj, mul_zero])
        (fun h => absurd (Finset.mem_univ 0) h)]
    nlinarith
  rcases sq_eq_one_iff.mp hw0_sq with hw0 | hw0
  · refine ⟨G, hG_orth, ?_, hG_inv⟩
    ext j
    by_cases hj : j = 0
    · subst hj; simp [w, hw0]
    · rw [Pi.single_apply, if_neg hj]; exact hw_zero j hj
  · -- Flip sign of coordinate 0 via D = diag(-1, 1, ..., 1)
    let D : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      Matrix.diagonal (fun i : Fin (q + 1) => if i = 0 then (-1 : ℝ) else 1)
    have hD_symm : Dᵀ = D := Matrix.diagonal_transpose _
    have hD_sq : D * D = 1 := by
      ext i j; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i = 0 <;> simp [hi]
      · simp [hij]
    have hD_mv : ∀ g : Fin (q + 1) → ℝ, D *ᵥ g = Function.update g 0 (-g 0) := fun g => by
      ext i; simp only [D, Matrix.mulVec_diagonal]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [Function.update, hi]
    refine ⟨D * G, ?_, ?_, ?_⟩
    · calc (D * G)ᵀ * (D * G) = Gᵀ * (Dᵀ * D) * G := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Gᵀ * 1 * G := by rw [hD_symm, hD_sq]
        _ = 1 := by rw [Matrix.mul_one, hG_orth]
    · ext j
      rw [← Matrix.mulVec_mulVec]
      change (D *ᵥ w) j = (Pi.single 0 (1 : ℝ) : Fin (q + 1) → ℝ) j
      rw [hD_mv]
      by_cases hj : j = 0
      · subst hj; simp [hw0]
      · simp [Function.update, hj, hw_zero j hj]
    · intro h hh
      rw [Matrix.transpose_mul, hD_symm]
      have hrew : ∀ g, h ((Gᵀ * D) *ᵥ g) = h (Gᵀ *ᵥ Function.update g 0 (-g 0)) := fun g => by
        rw [← Matrix.mulVec_mulVec, hD_mv]
      rw [gaussExpect_congr hrew]
      calc gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ Function.update g 0 (-g 0)))
          = gaussExpect (q + 1) (fun g => h (Gᵀ *ᵥ g)) :=
            gaussExpect_neg_coord 0 (h := fun g => h (Gᵀ *ᵥ g)) (polyGrowth_comp_mulVec Gᵀ hh)
        _ = gaussExpect (q + 1) h := hG_inv h hh

/-- Full `O(q)` orthogonal invariance of standard multivariate Gaussian expectation `gaussExpect q`. -/
theorem gaussExpect_orth : ∀ {q : ℕ} {Q : Matrix (Fin q) (Fin q) ℝ}, Qᵀ * Q = 1 →
    ∀ {h : (Fin q → ℝ) → ℝ}, PolyGrowth q h →
    gaussExpect q (fun g => h (Q *ᵥ g)) = gaussExpect q h := by
  intro q
  induction q with
  | zero =>
    intro Q _ h _
    exact gaussExpect_congr fun g => by congr 1; ext i; exact Fin.elim0 i
  | succ q ih =>
    intro Q hQ h hh
    set u : Fin (q + 1) → ℝ := Q *ᵥ Pi.single 0 1
    have hu : u ⬝ᵥ u = 1 := by
      have he0 : (Pi.single 0 (1 : ℝ) : Fin (q + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by
        simp [dotProduct, Pi.single_apply]
      calc u ⬝ᵥ u = (Q *ᵥ Pi.single 0 1) ⬝ᵥ (Q *ᵥ Pi.single 0 1) := rfl
        _ = Pi.single 0 1 ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ Pi.single 0 1)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        _ = Pi.single 0 1 ⬝ᵥ ((Qᵀ * Q) *ᵥ Pi.single 0 1) := by rw [Matrix.mulVec_mulVec]
        _ = 1 := by rw [hQ, Matrix.one_mulVec, he0]
    obtain ⟨G, hG_orth, hGu, hG_inv⟩ := exists_orth_to_e0_preserving_gaussExpect u hu
    have hG_right : G * Gᵀ = 1 := mul_eq_one_comm.mp hG_orth
    set R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := G * Q
    have hR_orth : Rᵀ * R = 1 := by
      calc Rᵀ * R = Qᵀ * (Gᵀ * G) * Q := by
            dsimp only [R]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Qᵀ * 1 * Q := by rw [hG_orth]
        _ = 1 := by rw [Matrix.mul_one, hQ]
    have hR_right : R * Rᵀ = 1 := mul_eq_one_comm.mp hR_orth
    have hRe0 : R *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      dsimp only [R]; rw [← Matrix.mulVec_mulVec]; exact hGu
    have hR_col0 : ∀ i : Fin (q + 1), R i 0 = if i = 0 then 1 else 0 := fun i => by
      have hi := congrFun hRe0 i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
    have hR_row0 : ∀ j : Fin (q + 1), j ≠ 0 → R 0 j = 0 := by
      have h00 : (R * Rᵀ) 0 0 = 1 := by rw [hR_right]; simp
      rw [Matrix.mul_apply] at h00
      simp only [Matrix.transpose_apply] at h00
      rw [Fin.sum_univ_succ] at h00
      have hR00 : R 0 0 = 1 := by simpa using hR_col0 0
      rw [hR00, one_mul] at h00
      have hsum0 : ∑ k : Fin q, R 0 k.succ * R 0 k.succ = 0 := by linarith
      intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
      have hle : R 0 k.succ * R 0 k.succ ≤ ∑ l : Fin q, R 0 l.succ * R 0 l.succ :=
        Finset.single_le_sum (f := fun l => R 0 l.succ * R 0 l.succ)
          (fun l _ => mul_self_nonneg _) (Finset.mem_univ k)
      have hnn : 0 ≤ R 0 k.succ * R 0 k.succ := mul_self_nonneg _
      exact mul_self_eq_zero.mp (le_antisymm (hle.trans_eq hsum0) hnn)
    let R' : Matrix (Fin q) (Fin q) ℝ := fun i j => R i.succ j.succ
    have hR'_orth : R'ᵀ * R' = 1 := by
      ext i j
      have hij : (Rᵀ * R) i.succ j.succ = (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) i.succ j.succ := by
        rw [hR_orth]
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at hij
      simp only [Matrix.transpose_apply, Matrix.one_apply, Fin.succ_inj] at hij ⊢
      rw [hR_row0 i.succ (Fin.succ_ne_zero i), zero_mul, zero_add] at hij
      simpa [Matrix.mul_apply, R'] using hij
    have hR_cons : ∀ (x : ℝ) (v : Fin q → ℝ), R *ᵥ Fin.cons x v = Fin.cons x (R' *ᵥ v) := fun x v => by
      ext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        rw [show R 0 0 = 1 by simpa using hR_col0 0, one_mul]
        have hz : ∑ l : Fin q, R 0 l.succ * v l = 0 :=
          Finset.sum_eq_zero fun l _ => by rw [hR_row0 l.succ (Fin.succ_ne_zero l), zero_mul]
        linarith
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, R']
        rw [show R k.succ 0 = 0 by simpa [Fin.succ_ne_zero] using hR_col0 k.succ, zero_mul, zero_add]
    have hQ_eq : Q = Gᵀ * R := by
      dsimp only [R]; rw [← Matrix.mul_assoc, hG_orth, Matrix.one_mul]
    let hG : (Fin (q + 1) → ℝ) → ℝ := fun w => h (Gᵀ *ᵥ w)
    have hhG : PolyGrowth (q + 1) hG := polyGrowth_comp_mulVec Gᵀ hh
    calc gaussExpect (q + 1) (fun g => h (Q *ᵥ g))
        = gaussExpect (q + 1) (fun g => hG (R *ᵥ g)) :=
          gaussExpect_congr fun g => by dsimp only [hG]; rw [hQ_eq, Matrix.mulVec_mulVec]
      _ = gaussExpect1D (fun x => gaussExpect q (fun v => hG (Fin.cons x (R' *ᵥ v)))) := by
          simp only [gaussExpect]
          exact gaussExpect1D_congr fun x => gaussExpect_congr fun v => by rw [hR_cons x v]
      _ = gaussExpect1D (fun x => gaussExpect q (fun v => hG (Fin.cons x v))) :=
          gaussExpect1D_congr fun x => ih hR'_orth (polyGrowth_cons_slice hhG x)
      _ = gaussExpect (q + 1) hG := rfl
      _ = gaussExpect (q + 1) h := hG_inv h hh

/-! #### Projections and Standard Moments of `g ~ N(0, I_q)` -/

/-- Projection of `g ~ N(0, I_q)` along any unit vector `u` (`u ⬝ᵥ u = 1`) has standard 1D normal law. -/
lemma gaussExpect_dot_unit {q : ℕ} {u : Fin q → ℝ} (hu : u ⬝ᵥ u = 1)
    {f : ℝ → ℝ} (hf : PolyGrowth 1 (fun v => f (v 0))) :
    gaussExpect q (fun g => f (u ⬝ᵥ g)) = gaussExpect1D f := by
  cases q with
  | zero =>
    have : u ⬝ᵥ u = 0 := by simp [dotProduct]
    linarith
  | succ q =>
    obtain ⟨Q, hQ_orth, _, hQe0⟩ := exists_orth_mulVec_e0 u hu
    have hQ_right : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ_orth
    have hQT_orth : (Qᵀ)ᵀ * Qᵀ = 1 := by rwa [Matrix.transpose_transpose]
    have hdot : ∀ g : Fin (q + 1) → ℝ, u ⬝ᵥ g = (Qᵀ *ᵥ g) 0 := fun g => by
      have h1 : u ⬝ᵥ g = g ⬝ᵥ (Q *ᵥ Pi.single 0 1) := by rw [← hQe0, dotProduct_comm]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp [dotProduct, Pi.single_apply]
    have hf_first : PolyGrowth (q + 1) (fun g => f (g 0)) := by
      rcases hf with ⟨hfc, C, hC, m, hbd⟩
      have hf1 : Continuous f := hfc.comp (continuous_pi fun _ => continuous_id)
      refine ⟨hf1.comp (continuous_apply 0), C, hC, m, fun g => ?_⟩
      have h0 := hbd (fun _ => g 0)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0
      have hle : |g 0| ^ m ≤ ∑ i : Fin (q + 1), |g i| ^ m :=
        Finset.single_le_sum (f := fun i => |g i| ^ m) (fun i _ => pow_nonneg (abs_nonneg _) m) (Finset.mem_univ 0)
      have h1 : 1 + |g 0| ^ m ≤ 1 + ∑ i : Fin (q + 1), |g i| ^ m := by linarith
      exact h0.trans (mul_le_mul_of_nonneg_left h1 hC)
    calc gaussExpect (q + 1) (fun g => f (u ⬝ᵥ g))
        = gaussExpect (q + 1) (fun g => f ((Qᵀ *ᵥ g) 0)) :=
          gaussExpect_congr fun g => by rw [hdot g]
      _ = gaussExpect (q + 1) (fun g => f (g 0)) :=
          gaussExpect_orth hQT_orth (h := fun g => f (g 0)) hf_first
      _ = gaussExpect1D f := gaussExpect_only_first hf

lemma gaussExpect_coord_sq {q : ℕ} (i : Fin q) : gaussExpect q (fun g => (g i) ^ 2) = 1 := by
  have hu : (Pi.single i (1 : ℝ) : Fin q → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by
    simp [dotProduct, Pi.single_apply]
  have hf : PolyGrowth 1 (fun v => (v 0) ^ 2) := by
    have hc := polyGrowth_coord (q := 1) 0
    simpa [sq] using polyGrowth_mul hc hc
  have h := gaussExpect_dot_unit (f := fun t => t ^ 2) hu hf
  rw [gaussExpect1D_sq] at h
  refine (gaussExpect_congr fun g => ?_).trans h
  simp [dotProduct, Pi.single_apply]

lemma gaussExpect_coord_mul {q : ℕ} (i j : Fin q) :
    gaussExpect q (fun g => g i * g j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
    simpa [sq] using gaussExpect_coord_sq i
  · simp only [if_neg hij]
    have hh : PolyGrowth q (fun g => g i * g j) :=
      polyGrowth_mul (polyGrowth_coord i) (polyGrowth_coord j)
    have hneg := gaussExpect_neg_coord i hh
    have hrew : ∀ g : Fin q → ℝ,
        Function.update g i (-g i) i * Function.update g i (-g i) j = -(g i * g j) := fun g => by
      simp [Function.update, Ne.symm hij]
    rw [gaussExpect_congr hrew] at hneg
    have hm1 : gaussExpect q (fun g => -(g i * g j)) = -gaussExpect q (fun g => g i * g j) := by
      have := gaussExpect_const_mul (-1) hh
      simpa using this
    linarith

lemma gaussExpect_coord_eq_zero {q : ℕ} (i : Fin q) : gaussExpect q (fun g => g i) = 0 := by
  have hh := polyGrowth_coord (q := q) i
  have hneg := gaussExpect_neg_coord i hh
  have hrew : ∀ g : Fin q → ℝ, Function.update g i (-g i) i = -g i := fun g => by simp
  rw [gaussExpect_congr hrew] at hneg
  have hm1 : gaussExpect q (fun g => -g i) = -gaussExpect q (fun g => g i) := by
    simpa using gaussExpect_const_mul (-1) hh
  linarith

/-! ### 5.5 Exact 2D Cone Integrals and Off-Strip Limit Theorems -/

lemma sq_add_one_mul_gaussPdf_le_two (x : ℝ) : (x ^ 2 + 1) * gaussPdf x ≤ 2 := by
  unfold gaussPdf
  have h1 : 1 + x ^ 2 / 2 ≤ rexp (x ^ 2 / 2) := rexp_ge_one_add_of_nonneg (by positivity)
  have h2 : (x ^ 2 + 1) / 2 ≤ rexp (x ^ 2 / 2) := by linarith
  have hrew : -(x ^ 2) / 2 = -(x ^ 2 / 2) := by ring
  rw [hrew, rexp_neg]
  have hpos : 0 < rexp (x ^ 2 / 2) := rexp_pos _
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

lemma gaussExpect2_eq_iter (h : ℝ → ℝ → ℝ) :
    gaussExpect 2 (fun u => h (u 0) (u 1)) = gaussExpect1D (fun x => gaussExpect1D (fun y => h x y)) := by
  simp only [gaussExpect, Fin.cons_zero, Fin.cons_one]

lemma gaussExpect3_drop_third (h : ℝ → ℝ → ℝ) :
    gaussExpect 3 (fun u => h (u 0) (u 1)) = gaussExpect 2 (fun u => h (u 0) (u 1)) := by
  simp only [gaussExpect, Fin.cons_zero, Fin.cons_one, gaussExpect1D_const]

/-- Smooth 3-class softmax cone indicator in `(U₀, U₁)` coordinates: equals `1/3` in expectation for all `T`. -/
noncomputable def coneSmooth (T x y : ℝ) : ℝ :=
  (1 + rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) +
       rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)))⁻¹

lemma coneSmooth_pos (T x y : ℝ) : 0 < coneSmooth T x y := by
  unfold coneSmooth
  have h1 := rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y))
  have h2 := rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y))
  exact inv_pos.mpr (by linarith)

lemma coneSmooth_le_one (T x y : ℝ) : coneSmooth T x y ≤ 1 := by
  unfold coneSmooth
  have hden : 1 ≤ 1 + rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) +
      rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)) := by
    linarith [rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)),
      rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y))]
  exact inv_le_one_of_one_le₀ hden

lemma continuous_coneSmooth (T : ℝ) : Continuous (fun p : ℝ × ℝ => coneSmooth T p.1 p.2) := by
  unfold coneSmooth
  refine ((continuous_const.add (continuous_rexp.comp
    (continuous_const.mul ((continuous_const.mul continuous_fst).sub continuous_snd)))).add
    (continuous_rexp.comp
    (continuous_const.mul ((continuous_const.mul continuous_fst).add continuous_snd)))).inv₀ fun p => ?_
  dsimp only [Function.comp_apply]
  linarith [rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * p.1 - p.2)),
    rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * p.1 + p.2))]

lemma coneSmooth_inside_bound {T δ x y : ℝ} (hT : 0 ≤ T) (h : Real.sqrt 3 * x ≥ |y| + δ) :
    |coneSmooth T x y - 1| ≤ 2 * rexp (-(T / Real.sqrt 2) * δ) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : δ ≤ Real.sqrt 3 * x - y := by linarith [le_abs_self y]
  have h2 : δ ≤ Real.sqrt 3 * x + y := by linarith [neg_abs_le y]
  have he1 : rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) ≤ rexp (-(T / Real.sqrt 2) * δ) :=
    rexp_mono (by nlinarith [div_nonneg hT hs2.le])
  have he2 : rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)) ≤ rexp (-(T / Real.sqrt 2) * δ) :=
    rexp_mono (by nlinarith [div_nonneg hT hs2.le])
  set a := rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y))
  set b := rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y))
  have ha : 0 < a := rexp_pos _
  have hb : 0 < b := rexp_pos _
  have hdiff : coneSmooth T x y - 1 = -(a + b) / (1 + a + b) := by
    have hcs : coneSmooth T x y = (1 + a + b)⁻¹ := rfl
    rw [hcs]
    have hden : 1 + a + b ≠ 0 := by linarith
    field_simp [hden]; ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos (by linarith : 0 < a + b), abs_of_pos (by linarith : 0 < 1 + a + b)]
  have hle1 : (a + b) / (1 + a + b) ≤ a + b := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

lemma coneSmooth_outside_bound {T δ x y : ℝ} (hT : 0 ≤ T) (h : Real.sqrt 3 * x ≤ |y| - δ) :
    |coneSmooth T x y| ≤ rexp (-(T / Real.sqrt 2) * δ) := by
  rw [abs_of_pos (coneSmooth_pos T x y)]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcase : -(Real.sqrt 3 * x - y) ≥ δ ∨ -(Real.sqrt 3 * x + y) ≥ δ := by
    rcases le_total 0 y with hy | hy
    · left; rw [abs_of_nonneg hy] at h; linarith
    · right; rw [abs_of_nonpos hy] at h; linarith
  unfold coneSmooth
  rcases hcase with hc | hc
  · have hexp : rexp ((T / Real.sqrt 2) * δ) ≤ rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) :=
      rexp_mono (by nlinarith [div_nonneg hT hs2.le])
    have hden : rexp ((T / Real.sqrt 2) * δ) ≤
        1 + rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) +
            rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)) := by
      linarith [rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y))]
    have hinv := inv_anti₀ (rexp_pos _) hden
    have hneg : -(T / Real.sqrt 2) * δ = -((T / Real.sqrt 2) * δ) := by ring
    rwa [hneg, rexp_neg]
  · have hexp : rexp ((T / Real.sqrt 2) * δ) ≤ rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)) :=
      rexp_mono (by nlinarith [div_nonneg hT hs2.le])
    have hden : rexp ((T / Real.sqrt 2) * δ) ≤
        1 + rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y)) +
            rexp (-(T / Real.sqrt 2) * (Real.sqrt 3 * x + y)) := by
      linarith [rexp_pos (-(T / Real.sqrt 2) * (Real.sqrt 3 * x - y))]
    have hinv := inv_anti₀ (rexp_pos _) hden
    have hneg : -(T / Real.sqrt 2) * δ = -((T / Real.sqrt 2) * δ) := by ring
    rwa [hneg, rexp_neg]

/-- Exact symmetry identity `E[coneSmooth T (U₀, U₁)] = 1/3` for all `T : ℝ` via 3×3 orthogonal rotation. -/
theorem gaussExpect_coneSmooth (T : ℝ) :
    gaussExpect 2 (fun u => coneSmooth T (u 0) (u 1)) = 1 / 3 := by
  let s : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i z =>
    rexp (T * z i) / (rexp (T * z 0) + rexp (T * z 1) + rexp (T * z 2))
  have hs_pg : ∀ i : Fin 3, PolyGrowth 3 (s i) := fun i => by
    have hden_pos : ∀ z : Fin 3 → ℝ, 0 < rexp (T * z 0) + rexp (T * z 1) + rexp (T * z 2) := fun z => by
      linarith [rexp_pos (T * z 0), rexp_pos (T * z 1), rexp_pos (T * z 2)]
    have hc : Continuous (s i) := by
      refine (continuous_rexp.comp (continuous_const.mul (continuous_apply i))).div ?_ (fun z => (hden_pos z).ne')
      exact ((continuous_rexp.comp (continuous_const.mul (continuous_apply 0))).add
        (continuous_rexp.comp (continuous_const.mul (continuous_apply 1)))).add
        (continuous_rexp.comp (continuous_const.mul (continuous_apply 2)))
    refine polyGrowth_of_bounded hc zero_le_one fun z => ?_
    have hpos : 0 < s i z := div_pos (rexp_pos _) (hden_pos z)
    rw [abs_of_pos hpos, div_le_one (hden_pos z)]
    have h0 := rexp_pos (T * z 0)
    have h1 := rexp_pos (T * z 1)
    have h2 := rexp_pos (T * z 2)
    fin_cases i
    · change rexp (T * z 0) ≤ _; linarith
    · change rexp (T * z 1) ≤ _; linarith
    · change rexp (T * z 2) ≤ _; linarith
  have hs01 : gaussExpect 3 (s 1) = gaussExpect 3 (s 0) := by
    have hrew : ∀ z : Fin 3 → ℝ, s 1 z = s 0 (z ∘ Equiv.swap 0 1) := fun z => by
      dsimp only [s, Function.comp_apply]
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h20 h21]
      ring
    rw [gaussExpect_congr hrew]
    exact gaussExpect_swap 0 1 (hs_pg 0)
  have hs02 : gaussExpect 3 (s 2) = gaussExpect 3 (s 0) := by
    have hrew : ∀ z : Fin 3 → ℝ, s 2 z = s 0 (z ∘ Equiv.swap 0 2) := fun z => by
      dsimp only [s, Function.comp_apply]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h10 h12]
      ring
    rw [gaussExpect_congr hrew]
    exact gaussExpect_swap 0 2 (hs_pg 0)
  have hs_sum : gaussExpect 3 (s 0) = 1 / 3 := by
    have h1 : ∀ z : Fin 3 → ℝ, s 0 z + s 1 z + s 2 z = 1 := fun z => by
      dsimp only [s]
      have hpos : rexp (T * z 0) + rexp (T * z 1) + rexp (T * z 2) ≠ 0 := by
        linarith [rexp_pos (T * z 0), rexp_pos (T * z 1), rexp_pos (T * z 2)]
      field_simp [hpos]
    have htot := gaussExpect_congr h1
    rw [gaussExpect_const, gaussExpect_add (polyGrowth_add (hs_pg 0) (hs_pg 1)) (hs_pg 2),
      gaussExpect_add (hs_pg 0) (hs_pg 1), hs01, hs02] at htot
    linarith
  -- Explicit 3×3 orthogonal matrix mapping (U₀, U₁, U₂) to (Z₀, Z₁, Z₂)
  set s2 : ℝ := Real.sqrt 2
  set s3 : ℝ := Real.sqrt 3
  set s6 : ℝ := Real.sqrt 6
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6_sq : s6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2_ne : s2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_ne : s3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6_ne : s6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6_eq : s6 = s2 * s3 := by
    dsimp only [s6, s2, s3]; rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let Q₃ : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![s2 / s3, 0, 1 / s3],
      ![-1 / s6, 1 / s2, 1 / s3],
      ![-1 / s6, -1 / s2, 1 / s3]]
  have hQ₃_orth : Q₃ᵀ * Q₃ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q₃, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hs2_ne, hs3_ne, hs6_ne] <;>
      nlinarith [hs2_sq, hs3_sq, hs6_sq, hs6_eq]
  have hmatch : ∀ u : Fin 3 → ℝ, s 0 (Q₃ *ᵥ u) = coneSmooth T (u 0) (u 1) := by
    intro u
    have hz0 : (Q₃ *ᵥ u) 0 = (s2 / s3) * u 0 + (1 / s3) * u 2 := by
      simp [Q₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hz1 : (Q₃ *ᵥ u) 1 = (-1 / s6) * u 0 + (1 / s2) * u 1 + (1 / s3) * u 2 := by
      simp [Q₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hz2 : (Q₃ *ᵥ u) 2 = (-1 / s6) * u 0 + (-1 / s2) * u 1 + (1 / s3) * u 2 := by
      simp [Q₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hd1 : (Q₃ *ᵥ u) 1 - (Q₃ *ᵥ u) 0 = -(s3 * u 0 - u 1) / s2 := by
      rw [hz0, hz1, hs6_eq]; field_simp [hs2_ne, hs3_ne]; linear_combination u 0 * (hs3_sq - hs2_sq)
    have hd2 : (Q₃ *ᵥ u) 2 - (Q₃ *ᵥ u) 0 = -(s3 * u 0 + u 1) / s2 := by
      rw [hz0, hz2, hs6_eq]; field_simp [hs2_ne, hs3_ne]; linear_combination u 0 * (hs3_sq - hs2_sq)
    dsimp only [s, coneSmooth]
    have he0 : rexp (T * (Q₃ *ᵥ u) 0) ≠ 0 := (rexp_pos _).ne'
    have hdiv1 : rexp (T * (Q₃ *ᵥ u) 1) / rexp (T * (Q₃ *ᵥ u) 0) =
        rexp (-(T / s2) * (s3 * u 0 - u 1)) := by
      rw [← rexp_sub]; congr 1
      calc T * (Q₃ *ᵥ u) 1 - T * (Q₃ *ᵥ u) 0 = T * ((Q₃ *ᵥ u) 1 - (Q₃ *ᵥ u) 0) := by ring
        _ = T * (-(s3 * u 0 - u 1) / s2) := by rw [hd1]
        _ = -(T / s2) * (s3 * u 0 - u 1) := by ring
    have hdiv2 : rexp (T * (Q₃ *ᵥ u) 2) / rexp (T * (Q₃ *ᵥ u) 0) =
        rexp (-(T / s2) * (s3 * u 0 + u 1)) := by
      rw [← rexp_sub]; congr 1
      calc T * (Q₃ *ᵥ u) 2 - T * (Q₃ *ᵥ u) 0 = T * ((Q₃ *ᵥ u) 2 - (Q₃ *ᵥ u) 0) := by ring
        _ = T * (-(s3 * u 0 + u 1) / s2) := by rw [hd2]
        _ = -(T / s2) * (s3 * u 0 + u 1) := by ring
    have hden_ne : rexp (T * (Q₃ *ᵥ u) 0) + rexp (T * (Q₃ *ᵥ u) 1) + rexp (T * (Q₃ *ᵥ u) 2) ≠ 0 := by
      linarith [rexp_pos (T * (Q₃ *ᵥ u) 0), rexp_pos (T * (Q₃ *ᵥ u) 1), rexp_pos (T * (Q₃ *ᵥ u) 2)]
    rw [← hdiv1, ← hdiv2]
    field_simp [he0, hden_ne]
  rw [← gaussExpect3_drop_third (coneSmooth T)]
  rw [← gaussExpect_congr hmatch, gaussExpect_orth hQ₃_orth (hs_pg 0), hs_sum]

/-- Uniform off-strip bound for 2D Gaussian expectations around the cone boundary `√3 x = |y|`. -/
lemma gaussExpect2D_strip_bound {F : ℝ → ℝ → ℝ} (hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    {B ε₀ δ : ℝ} (hB : 0 ≤ B) (hε₀ : 0 ≤ ε₀) (hδ : 0 < δ)
    (hglob : ∀ x y : ℝ, |F x y| ≤ B * (x ^ 2 + 1))
    (hoff : ∀ x y : ℝ, δ ≤ abs (Real.sqrt 3 * x - |y|) → |F x y| ≤ ε₀ * (x ^ 2 + 1)) :
    |gaussExpect 2 (fun u => F (u 0) (u 1))| ≤ 2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpoly : ∀ x y : ℝ, |F x y| ≤ B * (1 + |x| ^ 2) * (1 + |y| ^ 2) := fun x y => by
    have h1 := hglob x y
    rw [sq_abs, sq_abs]
    have h2 : (x ^ 2 + 1) ≤ (1 + x ^ 2) * (1 + y ^ 2) := by nlinarith [sq_nonneg x, sq_nonneg y]
    have h3 := mul_le_mul_of_nonneg_left h2 hB
    linarith
  rw [gaussExpect2_eq_iter, gaussExpect1D_swap_of_poly hFc hB hpoly]
  -- Bound inner x-integral for each fixed y
  have hinner : ∀ y : ℝ, |gaussExpect1D (fun x => F x y)| ≤ 2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ) := by
    intro y
    set a : ℝ := |y| / Real.sqrt 3
    set h : ℝ := δ / Real.sqrt 3
    have hh_pos : 0 < h := div_pos hδ hs3_pos
    have hFx_c : Continuous (fun x => F x y) := hFc.comp (continuous_id.prodMk continuous_const)
    have hFx_imp : ImpIntegrable (fun x => F x y * gaussPdf x) :=
      impIntegrable_poly_gaussPdf hFx_c hB (m := 2) (fun x => by rw [sq_abs]; linarith [hglob x y])
    have hsq1_imp : ImpIntegrable (fun x => (x ^ 2 + 1) * gaussPdf x) :=
      impIntegrable_poly_gaussPdf ((continuous_pow 2).add continuous_const) zero_le_one (m := 2)
        (fun x => by rw [abs_of_pos (by positivity), sq_abs]; linarith)
    have hsq1_val : impInt (fun x => (x ^ 2 + 1) * gaussPdf x) = 2 * gaussZ := by
      have hsq_imp : ImpIntegrable (fun x => x ^ 2 * gaussPdf x) :=
        impIntegrable_poly_gaussPdf (continuous_pow 2) zero_le_one (m := 2)
          (fun x => by rw [abs_of_nonneg (sq_nonneg x), sq_abs]; linarith)
      have h1_imp : ImpIntegrable (fun x => (1 : ℝ) * gaussPdf x) := by
        simpa using (⟨gaussZ, hasImpInt_gaussPdf⟩ : ImpIntegrable gaussPdf)
      have hsum := gaussExpect1D_add hsq_imp h1_imp
      rw [gaussExpect1D_sq, gaussExpect1D_one] at hsum
      unfold gaussExpect1D at hsum
      have hmul : gaussZ * (gaussZ⁻¹ * impInt (fun x => (x ^ 2 + 1) * gaussPdf x)) = gaussZ * (1 + 1) :=
        congrArg (gaussZ * ·) hsum
      rw [← mul_assoc, mul_inv_cancel₀ gaussZ_pos.ne', one_mul] at hmul
      linarith
    have hR_bd : ∀ R : ℝ, |a| + h + 1 ≤ R →
        |rInt (-R) R (fun x => F x y * gaussPdf x)| ≤
          ε₀ * rInt (-R) R (fun x => (x ^ 2 + 1) * gaussPdf x) + 4 * B * h := by
      intro R hR
      have hR1 : -R ≤ a - h := by linarith [neg_abs_le a]
      have hR2 : a - h ≤ a + h := by linarith
      have hR3 : a + h ≤ R := by linarith [le_abs_self a]
      have hg_c : Continuous (fun x => F x y * gaussPdf x) := hFx_c.mul continuous_gaussPdf
      have hq_c : Continuous (fun x => (x ^ 2 + 1) * gaussPdf x) :=
        ((continuous_pow 2).add continuous_const).mul continuous_gaussPdf
      have hsp1 := rInt_add_adjacent_of_continuousOn hR1 (hR2.trans hR3) hg_c.continuousOn
      have hsp2 := rInt_add_adjacent_of_continuousOn hR2 hR3 hg_c.continuousOn
      have hqsp1 := rInt_add_adjacent_of_continuousOn hR1 (hR2.trans hR3) hq_c.continuousOn
      have hqsp2 := rInt_add_adjacent_of_continuousOn hR2 hR3 hq_c.continuousOn
      have hoff_x : ∀ x : ℝ, (x ≤ a - h ∨ a + h ≤ x) →
          |F x y * gaussPdf x| ≤ ε₀ * ((x ^ 2 + 1) * gaussPdf x) := fun x hx => by
        rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
        have hdist : δ ≤ abs (Real.sqrt 3 * x - |y|) := by
          have hrew : Real.sqrt 3 * x - |y| = Real.sqrt 3 * (x - a) := by
            dsimp only [a]; field_simp [hs3_pos.ne']
          rw [hrew, abs_mul, abs_of_pos hs3_pos]
          have hxa : h ≤ |x - a| := by
            rcases hx with h1 | h2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          calc δ = Real.sqrt 3 * h := by dsimp only [h]; field_simp [hs3_pos.ne']
            _ ≤ Real.sqrt 3 * |x - a| := mul_le_mul_of_nonneg_left hxa hs3_pos.le
        have h1 := mul_le_mul_of_nonneg_right (hoff x y hdist) (gaussPdf_nonneg x)
        linarith
      have hb_left : |rInt (-R) (a - h) (fun x => F x y * gaussPdf x)| ≤
          ε₀ * rInt (-R) (a - h) (fun x => (x ^ 2 + 1) * gaussPdf x) :=
        abs_hasRInt_le_of_le hR1 (hasRInt_rInt (rIntegrable_of_continuousOn hR1 hg_c.continuousOn))
          (hasRInt_const_mul ε₀ (hasRInt_rInt (rIntegrable_of_continuousOn hR1 hq_c.continuousOn)))
          (fun x hx => hoff_x x (Or.inl hx.2))
      have hb_right : |rInt (a + h) R (fun x => F x y * gaussPdf x)| ≤
          ε₀ * rInt (a + h) R (fun x => (x ^ 2 + 1) * gaussPdf x) :=
        abs_hasRInt_le_of_le hR3 (hasRInt_rInt (rIntegrable_of_continuousOn hR3 hg_c.continuousOn))
          (hasRInt_const_mul ε₀ (hasRInt_rInt (rIntegrable_of_continuousOn hR3 hq_c.continuousOn)))
          (fun x hx => hoff_x x (Or.inr hx.1))
      have hb_mid : |rInt (a - h) (a + h) (fun x => F x y * gaussPdf x)| ≤ 4 * B * h := by
        have hpt : ∀ x ∈ Set.Icc (a - h) (a + h), |F x y * gaussPdf x| ≤ 2 * B := fun x _ => by
          rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
          calc |F x y| * gaussPdf x ≤ B * (x ^ 2 + 1) * gaussPdf x :=
                mul_le_mul_of_nonneg_right (hglob x y) (gaussPdf_nonneg x)
            _ = B * ((x ^ 2 + 1) * gaussPdf x) := by ring
            _ ≤ B * 2 := mul_le_mul_of_nonneg_left (sq_add_one_mul_gaussPdf_le_two x) hB
            _ = 2 * B := by ring
        have hle := abs_hasRInt_le_const hR2 (hasRInt_rInt (rIntegrable_of_continuousOn hR2 hg_c.continuousOn)) hpt
        have hlen : (a + h) - (a - h) = 2 * h := by ring
        linarith
      have hq_mid_nn : 0 ≤ rInt (a - h) (a + h) (fun x => (x ^ 2 + 1) * gaussPdf x) := by
        simpa using hasRInt_mono hR2 (hasRInt_const 0 (a - h) (a + h))
          (hasRInt_rInt (rIntegrable_of_continuousOn hR2 hq_c.continuousOn))
          (fun x _ => mul_nonneg (by positivity) (gaussPdf_nonneg x))
      have htri : |rInt (-R) R (fun x => F x y * gaussPdf x)| ≤
          |rInt (-R) (a - h) (fun x => F x y * gaussPdf x)| +
          |rInt (a - h) (a + h) (fun x => F x y * gaussPdf x)| +
          |rInt (a + h) R (fun x => F x y * gaussPdf x)| := by
        rw [← hsp1, ← hsp2]
        have h1 := abs_add_le (rInt (-R) (a - h) (fun x => F x y * gaussPdf x))
          (rInt (a - h) (a + h) (fun x => F x y * gaussPdf x) + rInt (a + h) R (fun x => F x y * gaussPdf x))
        have h2 := abs_add_le (rInt (a - h) (a + h) (fun x => F x y * gaussPdf x))
          (rInt (a + h) R (fun x => F x y * gaussPdf x))
        linarith
      nlinarith
    have hlim_bd : |impInt (fun x => F x y * gaussPdf x)| ≤ ε₀ * (2 * gaussZ) + 4 * B * h := by
      have hlhs := continuous_abs.continuousAt.tendsto.comp (hasImpInt_impInt hFx_imp).2
      have hrhs : Tendsto (fun R : ℝ => ε₀ * rInt (-R) R (fun x => (x ^ 2 + 1) * gaussPdf x) + 4 * B * h)
          atTop (𝓝 (ε₀ * (2 * gaussZ) + 4 * B * h)) := by
        rw [← hsq1_val]
        exact ((hasImpInt_impInt hsq1_imp).2.const_mul ε₀).add tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hlhs hrhs ((eventually_ge_atTop (|a| + h + 1)).mono hR_bd)
    unfold gaussExpect1D
    rw [abs_mul, abs_of_pos (inv_pos.mpr gaussZ_pos)]
    calc gaussZ⁻¹ * |impInt (fun x => F x y * gaussPdf x)|
        ≤ gaussZ⁻¹ * (ε₀ * (2 * gaussZ) + 4 * B * h) :=
          mul_le_mul_of_nonneg_left hlim_bd (inv_nonneg.mpr gaussZ_pos.le)
      _ = 2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ) := by
          dsimp only [h]; field_simp [gaussZ_pos.ne', hs3_pos.ne']
  -- Integrate uniform bound over outer variable y
  have houter_c : Continuous (fun y => gaussExpect1D (fun x => F x y)) := by
    have hmap : Continuous (fun p : ℝ × (Fin 1 → ℝ) => (p.2 0, p.1)) :=
      ((continuous_apply (0 : Fin 1)).comp continuous_snd).prodMk continuous_fst
    have h2 : Continuous (fun y => gaussExpect 1 (fun v => F (v 0) y)) :=
      continuous_gaussExpect_param 1 (H := fun p : ℝ × (Fin 1 → ℝ) => F (p.2 0) p.1)
        (hFc.comp hmap)
        (fun _ => ⟨Set.univ, Filter.univ_mem, B, hB, 2, fun y _ v => by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq_abs]
          linarith [hglob (v 0) y]⟩)
    refine h2.congr fun y => ?_
    simp only [gaussExpect, Fin.cons_zero]
  have houter_imp : ImpIntegrable (fun y => gaussExpect1D (fun x => F x y) * gaussPdf y) :=
    impIntegrable_poly_gaussPdf houter_c (C := 2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ)) (m := 0)
      (by positivity [gaussZ_pos]) (fun y => by
        have := hinner y
        have hnn : 0 ≤ 2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ) := by positivity [gaussZ_pos]
        nlinarith)
  have hconst_imp : ImpIntegrable (fun y => (2 * ε₀ + 4 * B * δ / (Real.sqrt 3 * gaussZ)) * gaussPdf y) :=
    ⟨_, hasImpInt_const_mul _ hasImpInt_gaussPdf⟩
  have hres := abs_gaussExpect1D_le houter_imp hconst_imp hinner
  rwa [gaussExpect1D_const] at hres

/-- Limit theorem for 2D cone expectations `E[h_β(U₀, U₁)] → c₀ / 3` under uniform off-strip convergence. -/
theorem gaussExpect2D_cone_const_limit {h : ℝ → ℝ → ℝ → ℝ} {M c₀ : ℝ} (hM : 0 ≤ M)
    (hcont : ∀ β > 0, Continuous (fun p : ℝ × ℝ => h β p.1 p.2))
    (hbd : ∀ β > 0, ∀ x y : ℝ, |h β x y| ≤ M)
    (hin : ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≥ |y| + δ → |h β x y - c₀| ≤ ε)
    (hout : ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≤ |y| - δ → |h β x y| ≤ ε) :
    Tendsto (fun β => gaussExpect 2 (fun u => h β (u 0) (u 1))) (𝓝[>] (0 : ℝ)) (𝓝 (c₀ / 3)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  set B : ℝ := M + |c₀| + 1
  have hB : 0 < B := by positivity
  set δ : ℝ := ε * Real.sqrt 3 * gaussZ / (16 * B)
  have hδ : 0 < δ := by positivity [gaussZ_pos]
  -- Pick T > 0 large enough that 2 * |c₀| * exp(-(T/√2)*δ) ≤ ε / 8
  have hexp_lim : Tendsto (fun T : ℝ => 2 * (|c₀| + 1) * rexp (-(T / Real.sqrt 2) * δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -(T / Real.sqrt 2) * δ) atTop atBot := by
      have hpos : 0 < δ / Real.sqrt 2 := div_pos hδ hs2
      have hrew : (fun T : ℝ => -(T / Real.sqrt 2) * δ) = fun T => -((δ / Real.sqrt 2) * T) := by
        ext T; ring
      rw [hrew]
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hpos)
    simpa using (tendsto_rexp_atBot.comp h1).const_mul (2 * (|c₀| + 1))
  have hT_ev := (Metric.tendsto_atTop.mp hexp_lim) (ε / 8) (by positivity)
  obtain ⟨T₀, hT₀⟩ := hT_ev
  set T : ℝ := max T₀ 1
  have hT_pos : 0 ≤ T := le_trans zero_le_one (le_max_right _ _)
  have hT_bd : 2 * (|c₀| + 1) * rexp (-(T / Real.sqrt 2) * δ) < ε / 8 := by
    have h := hT₀ T (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity [rexp_pos (-(T / Real.sqrt 2) * δ)])] at h
    exact h
  have h_in := hin δ hδ (ε / 8) (by positivity)
  have h_out := hout δ hδ (ε / 8) (by positivity)
  filter_upwards [self_mem_nhdsWithin, h_in, h_out] with β hβ hβ_in hβ_out
  rw [Real.dist_eq]
  have hβ_pos : 0 < β := hβ
  have hF_c : Continuous (fun p : ℝ × ℝ => h β p.1 p.2 - c₀ * coneSmooth T p.1 p.2) :=
    (hcont β hβ_pos).sub (continuous_const.mul (continuous_coneSmooth T))
  have hF_glob : ∀ x y : ℝ, |h β x y - c₀ * coneSmooth T x y| ≤ B * (x ^ 2 + 1) := fun x y => by
    have h1 := abs_sub (h β x y) (c₀ * coneSmooth T x y)
    have h2 : |c₀ * coneSmooth T x y| ≤ |c₀| := by
      rw [abs_mul, abs_of_pos (coneSmooth_pos T x y)]
      nlinarith [coneSmooth_le_one T x y, abs_nonneg c₀]
    have h3 : |h β x y - c₀ * coneSmooth T x y| ≤ B := by dsimp only [B]; linarith [hbd β hβ_pos x y]
    nlinarith [sq_nonneg x]
  have hF_off : ∀ x y : ℝ, δ ≤ abs (Real.sqrt 3 * x - |y|) →
      |h β x y - c₀ * coneSmooth T x y| ≤ (ε / 4) * (x ^ 2 + 1) := fun x y hdist => by
    have hdiff_le : |h β x y - c₀ * coneSmooth T x y| ≤ ε / 4 := by
      rcases le_total 0 (Real.sqrt 3 * x - |y|) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hdist
        have hin1 := hβ_in x y (by linarith)
        have hin2 := coneSmooth_inside_bound hT_pos (by linarith : Real.sqrt 3 * x ≥ |y| + δ)
        have hrew : h β x y - c₀ * coneSmooth T x y = (h β x y - c₀) - c₀ * (coneSmooth T x y - 1) := by ring
        rw [hrew]
        have htri := abs_sub (h β x y - c₀) (c₀ * (coneSmooth T x y - 1))
        rw [abs_mul] at htri
        have hmul : |c₀| * |coneSmooth T x y - 1| ≤ 2 * (|c₀| + 1) * rexp (-(T / Real.sqrt 2) * δ) := by
          have h1 := mul_le_mul_of_nonneg_left hin2 (abs_nonneg c₀)
          nlinarith [rexp_pos (-(T / Real.sqrt 2) * δ)]
        linarith
      · rw [abs_of_nonpos hneg] at hdist
        have hout1 := hβ_out x y (by linarith)
        have hout2 := coneSmooth_outside_bound hT_pos (by linarith : Real.sqrt 3 * x ≤ |y| - δ)
        have htri := abs_sub (h β x y) (c₀ * coneSmooth T x y)
        rw [abs_mul] at htri
        have hmul : |c₀| * |coneSmooth T x y| ≤ 2 * (|c₀| + 1) * rexp (-(T / Real.sqrt 2) * δ) := by
          have h1 := mul_le_mul_of_nonneg_left hout2 (abs_nonneg c₀)
          have h2 : |c₀| * rexp (-(T / Real.sqrt 2) * δ) ≤ 2 * (|c₀| + 1) * rexp (-(T / Real.sqrt 2) * δ) :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c₀]) (rexp_pos _).le
          linarith
        linarith
    nlinarith [sq_nonneg x]
  have hstrip := gaussExpect2D_strip_bound hF_c hB.le (by positivity) hδ hF_glob hF_off
  have hpair_c : Continuous (fun u : Fin 2 → ℝ => (u 0, u 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have hpg1 : PolyGrowth 2 (fun u => h β (u 0) (u 1)) :=
    polyGrowth_of_bounded (show Continuous (fun u : Fin 2 → ℝ => h β (u 0) (u 1)) from (hcont β hβ_pos).comp hpair_c)
      hM (fun u => hbd β hβ_pos (u 0) (u 1))
  have hpg2 : PolyGrowth 2 (fun u => c₀ * coneSmooth T (u 0) (u 1)) :=
    polyGrowth_const_mul c₀ (polyGrowth_of_bounded
      (show Continuous (fun u : Fin 2 → ℝ => coneSmooth T (u 0) (u 1)) from (continuous_coneSmooth T).comp hpair_c)
      zero_le_one (fun u => by rw [abs_of_pos (coneSmooth_pos T _ _)]; exact coneSmooth_le_one T _ _))
  have hsub := gaussExpect_sub hpg1 hpg2
  have hcm := gaussExpect_const_mul c₀ (polyGrowth_of_bounded
    (show Continuous (fun u : Fin 2 → ℝ => coneSmooth T (u 0) (u 1)) from (continuous_coneSmooth T).comp hpair_c)
    zero_le_one (fun u => by rw [abs_of_pos (coneSmooth_pos T _ _)]; exact coneSmooth_le_one T _ _))
  rw [hcm, gaussExpect_coneSmooth T] at hsub
  rw [hsub] at hstrip
  have hval : 4 * B * δ / (Real.sqrt 3 * gaussZ) = ε / 4 := by
    dsimp only [δ]; field_simp [hB.ne', hs3.ne', gaussZ_pos.ne']; ring
  have hrew : c₀ * (1 / 3) = c₀ / 3 := by ring
  rw [hrew] at hstrip
  linarith

/-- Exact inner 1D cone integral `∫_a^∞ (x^2 - 1) exp(-x^2/2) dx = a exp(-a^2/2)`. -/
lemma hasImpIntIci_sq_sub_one_gaussPdf (a : ℝ) :
    HasImpIntIci a (fun x => (x ^ 2 - 1) * gaussPdf x) (a * gaussPdf a) := by
  have hf : Continuous (fun x => (x ^ 2 - 1) * gaussPdf x) :=
    ((continuous_pow 2).sub continuous_const).mul continuous_gaussPdf
  have hF : Continuous (fun x => -x * gaussPdf x) := continuous_id.neg.mul continuous_gaussPdf
  have hlim : Tendsto (fun x : ℝ => -x * gaussPdf x) atTop (𝓝 0) := by
    have h := (tendsto_pow_mul_gaussPdf_atTop 1).const_mul (-1 : ℝ)
    simp only [pow_one, mul_zero] at h
    exact h.congr fun x => by ring
  have h := hasImpIntIci_of_hasDerivAt (a := a) hf.continuousOn hF.continuousOn
    (fun x _ => hasDerivAt_neg_id_mul_gaussPdf x) hlim
  convert h using 1; ring

/-- Exact outer 1D cone integral `∫_{-∞}^∞ (|y|/√3) exp(-y^2/6) exp(-y^2/2) dy = √3 / 2`. -/
lemma hasImpInt_cone_outer :
    HasImpInt (fun y : ℝ => (|y| / Real.sqrt 3 * gaussPdf (|y| / Real.sqrt 3)) * gaussPdf y)
      (Real.sqrt 3 / 2) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let g : ℝ → ℝ := fun y => (|y| / Real.sqrt 3 * gaussPdf (|y| / Real.sqrt 3)) * gaussPdf y
  have hgc : Continuous g :=
    (((continuous_abs.div_const _).mul (continuous_gaussPdf.comp (continuous_abs.div_const _))).mul
      continuous_gaussPdf)
  have heven : ∀ y : ℝ, g (-y) = g y := fun y => by dsimp only [g]; rw [abs_neg, gaussPdf_neg]
  have hici : HasImpIntIci 0 g (Real.sqrt 3 / 4) := by
    let F : ℝ → ℝ := fun y => -(Real.sqrt 3 / 4) * rexp (-(2 * y ^ 2 / 3))
    let f : ℝ → ℝ := fun y => (y / Real.sqrt 3) * rexp (-(2 * y ^ 2 / 3))
    have hFc : Continuous F :=
      continuous_const.mul (continuous_rexp.comp (((continuous_const.mul (continuous_pow 2)).div_const 3).neg))
    have hfc : Continuous f :=
      (continuous_id.div_const _).mul (continuous_rexp.comp (((continuous_const.mul (continuous_pow 2)).div_const 3).neg))
    have hFd : ∀ y > (0 : ℝ), HasDerivAt F (f y) y := fun y _ => by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      have harg : HasDerivAt (fun t : ℝ => -(2 * t ^ 2 / 3)) (-(4 * y / 3)) y := by
        have hm := hasDerivAt_const_mul_real (-(2 / 3 : ℝ)) hp
        convert hm using 1
        · ext t; ring
        · ring
      have hc := (hasDerivAt_rexp (-(2 * y ^ 2 / 3))).comp y harg
      have htot := hasDerivAt_const_mul_real (-(Real.sqrt 3 / 4)) hc
      convert htot using 1
      dsimp only [f]
      field_simp [hs3.ne']; rw [hs3_sq]
    have hFlim : Tendsto F atTop (𝓝 0) := by
      have harg_bot : Tendsto (fun y : ℝ => -(2 * y ^ 2 / 3)) atTop atBot := by
        have hsq : Tendsto (fun y : ℝ => y ^ 2) atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro b; refine ⟨max b 1, fun y hy => ?_⟩
          have h1 : 1 ≤ y := (le_max_right b 1).trans hy
          have h2 : b ≤ y := (le_max_left b 1).trans hy
          nlinarith
        have hrew : (fun y : ℝ => -(2 * y ^ 2 / 3)) = fun y => -((2 / 3 : ℝ) * y ^ 2) := by ext y; ring
        rw [hrew]
        exact tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop (by norm_num))
      have h := (tendsto_rexp_atBot.comp harg_bot).const_mul (-(Real.sqrt 3 / 4))
      rw [mul_zero] at h
      exact h
    have hici_f := hasImpIntIci_of_hasDerivAt hfc.continuousOn hFc.continuousOn hFd hFlim
    have hF0 : 0 - F 0 = Real.sqrt 3 / 4 := by dsimp only [F]; simp [rexp_zero]
    rw [hF0] at hici_f
    have hmatch : ∀ y ≥ (0 : ℝ), f y = g y := fun y hy => by
      dsimp only [f, g, gaussPdf]
      rw [abs_of_nonneg hy, mul_assoc, ← rexp_add]
      congr 1; congr 1
      field_simp [hs3.ne']; nlinarith [hs3_sq]
    refine ⟨fun R hR => rIntegrable_of_continuousOn hR hgc.continuousOn, ?_⟩
    refine hici_f.2.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have h1 := hasRInt_congr hR (fun y hy => hmatch y hy.1.le) (hasRInt_rInt (hici_f.1 R hR))
    exact (rInt_eq_of_hasRInt h1).symm
  have htot := hasImpInt_of_even_ici heven
    (fun R hR => rIntegrable_of_continuousOn (by linarith) hgc.continuousOn)
    (fun R hR => rInt_add_adjacent_of_continuousOn (a := -R) (c := 0) (b := R) (by linarith) (by linarith) hgc.continuousOn)
    hici
  convert htot using 1; ring

private lemma impInt_sq_add_one_gaussPdf :
    impInt (fun x => (x ^ 2 + 1) * gaussPdf x) = 2 * gaussZ := by
  have hsq_imp : ImpIntegrable (fun x => x ^ 2 * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) zero_le_one (m := 2)
      (fun x => by rw [abs_of_nonneg (sq_nonneg x), sq_abs]; linarith)
  have h1_imp : ImpIntegrable (fun x => (1 : ℝ) * gaussPdf x) := by
    simpa using (⟨gaussZ, hasImpInt_gaussPdf⟩ : ImpIntegrable gaussPdf)
  have hsum := gaussExpect1D_add hsq_imp h1_imp
  rw [gaussExpect1D_sq, gaussExpect1D_one] at hsum
  unfold gaussExpect1D at hsum
  have hmul : gaussZ * (gaussZ⁻¹ * impInt (fun x => (x ^ 2 + 1) * gaussPdf x)) = gaussZ * (1 + 1) :=
    congrArg (gaussZ * ·) hsum
  rw [← mul_assoc, mul_inv_cancel₀ gaussZ_pos.ne', one_mul] at hmul
  linarith

private lemma gaussExpect2D_cone_inner_err {f : ℝ → ℝ → ℝ} {M c₀ ε δ : ℝ}
    (hM : 0 ≤ M) (hε : 0 < ε) (hδ : 0 < δ)
    (hfc : Continuous (fun p : ℝ × ℝ => f p.1 p.2))
    (hfbd : ∀ x y : ℝ, |f x y| ≤ M)
    (hfin : ∀ x y : ℝ, Real.sqrt 3 * x ≥ |y| + δ → |f x y - c₀| ≤ ε / 4)
    (hfout : ∀ x y : ℝ, Real.sqrt 3 * x ≤ |y| - δ → |f x y| ≤ ε / 4) (y : ℝ) :
    |gaussExpect1D (fun x => f x y * (x ^ 2 - 1)) -
      gaussZ⁻¹ * (c₀ * (|y| / Real.sqrt 3 * gaussPdf (|y| / Real.sqrt 3)))| ≤
    ε / 2 + (4 * M + 2 * |c₀| + 1) * δ / (Real.sqrt 3 * gaussZ) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set B : ℝ := 4 * M + 2 * |c₀| + 1
  set a : ℝ := |y| / Real.sqrt 3
  set s : ℝ := δ / Real.sqrt 3
  have hs_pos : 0 < s := div_pos hδ hs3
  have hfx_c : Continuous (fun x => f x y * (x ^ 2 - 1)) :=
    (hfc.comp (continuous_id.prodMk continuous_const)).mul ((continuous_pow 2).sub continuous_const)
  have hKx_c : Continuous (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) := hfx_c.mul continuous_gaussPdf
  have hKx_imp : ImpIntegrable (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf hfx_c hM (m := 2) (fun x => by
      rw [abs_mul, sq_abs]
      have hx : |x ^ 2 - 1| ≤ 1 + x ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
      exact mul_le_mul (hfbd x y) hx (abs_nonneg _) hM)
  have hq_c : Continuous (fun x => (x ^ 2 + 1) * gaussPdf x) :=
    ((continuous_pow 2).add continuous_const).mul continuous_gaussPdf
  have hq_imp : ImpIntegrable (fun x => (x ^ 2 + 1) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf ((continuous_pow 2).add continuous_const) zero_le_one (m := 2)
      (fun x => by rw [abs_of_pos (by positivity), sq_abs]; linarith)
  have hbase_c : Continuous (fun x => (x ^ 2 - 1) * gaussPdf x) :=
    ((continuous_pow 2).sub continuous_const).mul continuous_gaussPdf
  have hici := hasImpIntIci_sq_sub_one_gaussPdf a
  have hR_bd : ∀ R : ℝ, |a| + s + 1 ≤ R →
      |rInt (-R) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
        c₀ * rInt a R (fun x => (x ^ 2 - 1) * gaussPdf x)| ≤
        (ε / 4) * rInt (-R) R (fun x => (x ^ 2 + 1) * gaussPdf x) + B * s := by
    intro R hR
    have h1 : -R ≤ a - s := by linarith [neg_abs_le a]
    have h2 : a - s ≤ a + s := by linarith
    have h3 : a + s ≤ R := by linarith [le_abs_self a]
    have ha_le_as : a ≤ a + s := by linarith
    have hsp1 := rInt_add_adjacent_of_continuousOn h1 (h2.trans h3) hKx_c.continuousOn
    have hsp2 := rInt_add_adjacent_of_continuousOn h2 h3 hKx_c.continuousOn
    have hbsp := rInt_add_adjacent_of_continuousOn ha_le_as h3 hbase_c.continuousOn
    have hqsp1 := rInt_add_adjacent_of_continuousOn h1 (h2.trans h3) hq_c.continuousOn
    have hqsp2 := rInt_add_adjacent_of_continuousOn h2 h3 hq_c.continuousOn
    have hb_left : |rInt (-R) (a - s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x)| ≤
        (ε / 4) * rInt (-R) (a - s) (fun x => (x ^ 2 + 1) * gaussPdf x) :=
      abs_hasRInt_le_of_le (a := -R) (b := a - s) h1
        (hasRInt_rInt (rIntegrable_of_continuousOn h1 hKx_c.continuousOn))
        (hasRInt_const_mul (ε / 4) (hasRInt_rInt (rIntegrable_of_continuousOn h1 hq_c.continuousOn)))
        (fun x hx => by
          rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos x)]
          have hle : Real.sqrt 3 * x ≤ |y| - δ := by
            have ha' : Real.sqrt 3 * a = |y| := by dsimp only [a]; field_simp [hs3.ne']
            have hs' : Real.sqrt 3 * s = δ := by dsimp only [s]; field_simp [hs3.ne']
            have hmul := mul_le_mul_of_nonneg_left hx.2 hs3.le
            linarith
          have h1' := hfout x y hle
          have h2' : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by rw [abs_le]; constructor <;> linarith [sq_nonneg x]
          have h3' := mul_le_mul h1' h2' (abs_nonneg _) (by positivity)
          have h4' := mul_le_mul_of_nonneg_right h3' (gaussPdf_nonneg x)
          linarith)
    have hb_right : |rInt (a + s) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
          c₀ * rInt (a + s) R (fun x => (x ^ 2 - 1) * gaussPdf x)| ≤
        (ε / 4) * rInt (a + s) R (fun x => (x ^ 2 + 1) * gaussPdf x) := by
      have hr1 := hasRInt_rInt (rIntegrable_of_continuousOn h3 hKx_c.continuousOn)
      have hr2 := hasRInt_const_mul c₀ (hasRInt_rInt (rIntegrable_of_continuousOn h3 hbase_c.continuousOn))
      exact abs_hasRInt_le_of_le (a := a + s) (b := R) h3 (hasRInt_sub hr1 hr2)
        (hasRInt_const_mul (ε / 4) (hasRInt_rInt (rIntegrable_of_continuousOn h3 hq_c.continuousOn)))
        (fun x hx => by
          have hrew : f x y * (x ^ 2 - 1) * gaussPdf x - c₀ * ((x ^ 2 - 1) * gaussPdf x) =
              (f x y - c₀) * ((x ^ 2 - 1) * gaussPdf x) := by ring
          rw [hrew, abs_mul, abs_mul, abs_of_pos (gaussPdf_pos x)]
          have hge : Real.sqrt 3 * x ≥ |y| + δ := by
            have ha' : Real.sqrt 3 * a = |y| := by dsimp only [a]; field_simp [hs3.ne']
            have hs' : Real.sqrt 3 * s = δ := by dsimp only [s]; field_simp [hs3.ne']
            have hmul := mul_le_mul_of_nonneg_left hx.1 hs3.le
            linarith
          have h1' := hfin x y hge
          have h2' : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by rw [abs_le]; constructor <;> linarith [sq_nonneg x]
          have h3' := mul_le_mul h1' h2' (abs_nonneg _) (by positivity)
          have h4' := mul_le_mul_of_nonneg_right h3' (gaussPdf_nonneg x)
          linarith)
    have hb_mid1 : |rInt (a - s) (a + s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x)| ≤ 4 * M * s := by
      have hle := abs_hasRInt_le_const h2 (hasRInt_rInt (rIntegrable_of_continuousOn h2 hKx_c.continuousOn))
        (fun x _ => by
          rw [abs_mul, abs_mul, abs_of_pos (gaussPdf_pos x)]
          have hx : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by rw [abs_le]; constructor <;> linarith [sq_nonneg x]
          calc |f x y| * |x ^ 2 - 1| * gaussPdf x ≤ M * (x ^ 2 + 1) * gaussPdf x :=
                mul_le_mul_of_nonneg_right (mul_le_mul (hfbd x y) hx (abs_nonneg _) hM) (gaussPdf_nonneg x)
            _ = M * ((x ^ 2 + 1) * gaussPdf x) := by ring
            _ ≤ M * 2 := mul_le_mul_of_nonneg_left (sq_add_one_mul_gaussPdf_le_two x) hM
            _ = 2 * M := by ring)
      linarith
    have hb_mid2 : |c₀ * rInt a (a + s) (fun x => (x ^ 2 - 1) * gaussPdf x)| ≤ 2 * |c₀| * s := by
      rw [abs_mul]
      have hle := abs_hasRInt_le_const ha_le_as (hasRInt_rInt (rIntegrable_of_continuousOn ha_le_as hbase_c.continuousOn))
        (fun x _ => by
          rw [abs_mul, abs_of_pos (gaussPdf_pos x)]
          have hx : |x ^ 2 - 1| ≤ x ^ 2 + 1 := by rw [abs_le]; constructor <;> linarith [sq_nonneg x]
          exact (mul_le_mul_of_nonneg_right hx (gaussPdf_nonneg x)).trans (sq_add_one_mul_gaussPdf_le_two x))
      have hlen : (a + s) - a = s := by ring
      rw [hlen] at hle
      have := mul_le_mul_of_nonneg_left hle (abs_nonneg c₀)
      linarith
    have hq_mid_nn : 0 ≤ rInt (a - s) (a + s) (fun x => (x ^ 2 + 1) * gaussPdf x) := by
      simpa using hasRInt_mono h2 (hasRInt_const 0 (a - s) (a + s))
        (hasRInt_rInt (rIntegrable_of_continuousOn h2 hq_c.continuousOn))
        (fun x _ => mul_nonneg (by positivity) (gaussPdf_nonneg x))
    have hdecomp : rInt (-R) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
          c₀ * rInt a R (fun x => (x ^ 2 - 1) * gaussPdf x) =
        rInt (-R) (a - s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) +
        rInt (a - s) (a + s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) +
        (rInt (a + s) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
          c₀ * rInt (a + s) R (fun x => (x ^ 2 - 1) * gaussPdf x)) -
        c₀ * rInt a (a + s) (fun x => (x ^ 2 - 1) * gaussPdf x) := by
      rw [← hsp1, ← hsp2, ← hbsp]; ring
    rw [hdecomp]
    have ht1 := abs_sub
      (rInt (-R) (a - s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) +
       rInt (a - s) (a + s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) +
       (rInt (a + s) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
         c₀ * rInt (a + s) R (fun x => (x ^ 2 - 1) * gaussPdf x)))
      (c₀ * rInt a (a + s) (fun x => (x ^ 2 - 1) * gaussPdf x))
    have ht2 := abs_add_le
      (rInt (-R) (a - s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) +
       rInt (a - s) (a + s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x))
      (rInt (a + s) R (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) -
        c₀ * rInt (a + s) R (fun x => (x ^ 2 - 1) * gaussPdf x))
    have ht3 := abs_add_le
      (rInt (-R) (a - s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x))
      (rInt (a - s) (a + s) (fun x => f x y * (x ^ 2 - 1) * gaussPdf x))
    have hqm : 0 ≤ (ε / 4) * rInt (a - s) (a + s) (fun x => (x ^ 2 + 1) * gaussPdf x) :=
      mul_nonneg (by positivity) hq_mid_nn
    have hB_le : 4 * M * s + 2 * |c₀| * s ≤ B * s := by
      dsimp only [B]; nlinarith [hs_pos]
    have hq_tot : (ε / 4) * rInt (-R) (a - s) (fun x => (x ^ 2 + 1) * gaussPdf x) +
        (ε / 4) * rInt (a - s) (a + s) (fun x => (x ^ 2 + 1) * gaussPdf x) +
        (ε / 4) * rInt (a + s) R (fun x => (x ^ 2 + 1) * gaussPdf x) =
        (ε / 4) * rInt (-R) R (fun x => (x ^ 2 + 1) * gaussPdf x) := by
      rw [← hqsp1, ← hqsp2]; ring
    linarith [ht1, ht2, ht3, hb_left, hb_right, hb_mid1, hb_mid2, hqm, hB_le, hq_tot]
  have hlim_bd : |impInt (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) - c₀ * (a * gaussPdf a)| ≤
      (ε / 4) * (2 * gaussZ) + B * s := by
    have hlhs := continuous_abs.continuousAt.tendsto.comp
      ((hasImpInt_impInt hKx_imp).2.sub (hici.2.const_mul c₀))
    have hrhs : Tendsto (fun R : ℝ => (ε / 4) * rInt (-R) R (fun x => (x ^ 2 + 1) * gaussPdf x) + B * s)
        atTop (𝓝 ((ε / 4) * (2 * gaussZ) + B * s)) := by
      rw [← impInt_sq_add_one_gaussPdf]
      exact ((hasImpInt_impInt hq_imp).2.const_mul (ε / 4)).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlhs hrhs ((eventually_ge_atTop (|a| + s + 1)).mono hR_bd)
  unfold gaussExpect1D
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr gaussZ_pos)]
  calc gaussZ⁻¹ * |impInt (fun x => f x y * (x ^ 2 - 1) * gaussPdf x) - c₀ * (a * gaussPdf a)|
      ≤ gaussZ⁻¹ * ((ε / 4) * (2 * gaussZ) + B * s) :=
        mul_le_mul_of_nonneg_left hlim_bd (inv_nonneg.mpr gaussZ_pos.le)
    _ = ε / 2 + B * δ / (Real.sqrt 3 * gaussZ) := by
        dsimp only [s]; field_simp [gaussZ_pos.ne', hs3.ne']; ring

/-- Limit theorem for the exact 2D selection-bias eigenvalue `E[h_β(U₀, U₁)(U₀² - 1)] → c₀ √3 / (2 Z_G²)`. -/
theorem gaussExpect2D_cone_limit {h : ℝ → ℝ → ℝ → ℝ} {M c₀ : ℝ} (hM : 0 ≤ M)
    (hcont : ∀ β > 0, Continuous (fun p : ℝ × ℝ => h β p.1 p.2))
    (hbd : ∀ β > 0, ∀ x y : ℝ, |h β x y| ≤ M)
    (hin : ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≥ |y| + δ → |h β x y - c₀| ≤ ε)
    (hout : ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≤ |y| - δ → |h β x y| ≤ ε) :
    Tendsto (fun β => gaussExpect 2 (fun u => h β (u 0) (u 1) * ((u 0) ^ 2 - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (c₀ * Real.sqrt 3 / (2 * gaussZ ^ 2))) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B : ℝ := 4 * M + 2 * |c₀| + 1
  have hB : 0 < B := by positivity
  set δ : ℝ := ε * Real.sqrt 3 * gaussZ / (4 * B)
  have hδ : 0 < δ := by positivity [gaussZ_pos]
  have h_in := hin δ hδ (ε / 4) (by positivity)
  have h_out := hout δ hδ (ε / 4) (by positivity)
  filter_upwards [self_mem_nhdsWithin, h_in, h_out] with β hβ hβ_in hβ_out
  rw [Real.dist_eq]
  have hβ_pos : 0 < β := hβ
  let K : ℝ × ℝ → ℝ := fun p => h β p.1 p.2 * (p.1 ^ 2 - 1)
  have hKc : Continuous K := (hcont β hβ_pos).mul (((continuous_pow 2).comp continuous_fst).sub continuous_const)
  have hKbd : ∀ x y : ℝ, |K (x, y)| ≤ M * (1 + |x| ^ 2) * (1 + |y| ^ 2) := fun x y => by
    dsimp only [K]; rw [abs_mul, sq_abs, sq_abs]
    have hx : |x ^ 2 - 1| ≤ 1 + x ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
    have h1 := mul_le_mul (hbd β hβ_pos x y) hx (abs_nonneg _) hM
    have h2 : M * (1 + x ^ 2) * 1 ≤ M * (1 + x ^ 2) * (1 + y ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg y]) (mul_nonneg hM (by positivity))
    linarith
  have hswap : gaussExpect 2 (fun u => h β (u 0) (u 1) * ((u 0) ^ 2 - 1)) =
      gaussExpect1D (fun y => gaussExpect1D (fun x => K (x, y))) := by
    change gaussExpect 2 (fun u => K (u 0, u 1)) = _
    rw [gaussExpect2_eq_iter (fun x y => K (x, y))]
    exact gaussExpect1D_swap_of_poly (H := K) hKc hM hKbd
  rw [hswap]
  let target : ℝ → ℝ := fun y => gaussZ⁻¹ * (c₀ * (|y| / Real.sqrt 3 * gaussPdf (|y| / Real.sqrt 3)))
  have hinner_err : ∀ y : ℝ,
      |gaussExpect1D (fun x => K (x, y)) - target y| ≤ ε / 2 + B * δ / (Real.sqrt 3 * gaussZ) :=
    fun y => gaussExpect2D_cone_inner_err hM hε hδ (hcont β hβ_pos) (hbd β hβ_pos) hβ_in hβ_out y
  have htarget_imp : ImpIntegrable (fun y => target y * gaussPdf y) := by
    have h := hasImpInt_const_mul (gaussZ⁻¹ * c₀) hasImpInt_cone_outer
    refine ⟨_, hasImpInt_congr (fun y => by dsimp only [target]; ring) h⟩
  have htarget_val : gaussExpect1D target = c₀ * Real.sqrt 3 / (2 * gaussZ ^ 2) := by
    unfold gaussExpect1D
    have h := hasImpInt_const_mul (gaussZ⁻¹ * c₀) hasImpInt_cone_outer
    have h' : HasImpInt (fun y => target y * gaussPdf y) (gaussZ⁻¹ * c₀ * (Real.sqrt 3 / 2)) :=
      hasImpInt_congr (fun y => by dsimp only [target]; ring) h
    rw [impInt_eq_of_hasImpInt h']
    field_simp [gaussZ_pos.ne']
  have houter_c : Continuous (fun y => gaussExpect1D (fun x => K (x, y))) := by
    have h2 : Continuous (fun y => gaussExpect 1 (fun v => K (v 0, y))) :=
      continuous_gaussExpect_param 1 (H := fun p : ℝ × (Fin 1 → ℝ) => K (p.2 0, p.1))
        (hKc.comp (((continuous_apply 0).comp continuous_snd).prodMk continuous_fst))
        (fun _ => ⟨Set.univ, Filter.univ_mem, M, hM, 2, fun y _ v => by
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sq_abs]
          dsimp only [K]; rw [abs_mul]
          have hx : |(v 0) ^ 2 - 1| ≤ 1 + (v 0) ^ 2 := by rw [abs_le]; constructor <;> linarith [sq_nonneg (v 0)]
          exact mul_le_mul (hbd β hβ_pos (v 0) y) hx (abs_nonneg _) hM⟩)
    refine h2.congr fun y => ?_
    simp only [gaussExpect, Fin.cons_zero]
  have htarget_le : ∀ y : ℝ, |target y| ≤ gaussZ⁻¹ * |c₀| * (1 + |y| / Real.sqrt 3) := fun y => by
    dsimp only [target]
    rw [abs_mul, abs_of_pos (inv_pos.mpr gaussZ_pos), abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (abs_nonneg y) hs3.le), abs_of_pos (gaussPdf_pos _)]
    have hp := gaussPdf_le_one (|y| / Real.sqrt 3)
    have hnn : 0 ≤ |y| / Real.sqrt 3 := div_nonneg (abs_nonneg y) hs3.le
    have h1 : |y| / Real.sqrt 3 * gaussPdf (|y| / Real.sqrt 3) ≤ 1 + |y| / Real.sqrt 3 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.mpr gaussZ_pos.le) (abs_nonneg c₀))
    linarith
  have houter_imp : ImpIntegrable (fun y => gaussExpect1D (fun x => K (x, y)) * gaussPdf y) := by
    set E0 : ℝ := ε / 2 + B * δ / (Real.sqrt 3 * gaussZ)
    refine impIntegrable_poly_gaussPdf houter_c (C := E0 + gaussZ⁻¹ * |c₀| * (1 + (Real.sqrt 3)⁻¹)) (m := 1)
      (by positivity [gaussZ_pos]) fun y => ?_
    have h1 := hinner_err y
    have h2 := htarget_le y
    have htri := abs_add_le (gaussExpect1D (fun x => K (x, y)) - target y) (target y)
    rw [sub_add_cancel] at htri
    have hrew : |y| / Real.sqrt 3 = (Real.sqrt 3)⁻¹ * |y| := by rw [div_eq_inv_mul]
    rw [hrew] at h2
    have h3 : 1 + (Real.sqrt 3)⁻¹ * |y| ≤ (1 + (Real.sqrt 3)⁻¹) * (1 + |y| ^ 1) := by
      rw [pow_one]; nlinarith [abs_nonneg y, inv_nonneg.mpr hs3.le]
    have h4 : gaussZ⁻¹ * |c₀| * (1 + (Real.sqrt 3)⁻¹ * |y|) ≤
        gaussZ⁻¹ * |c₀| * (1 + (Real.sqrt 3)⁻¹) * (1 + |y| ^ 1) := by
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ gaussZ⁻¹ * |c₀| by positivity [gaussZ_pos])
      linarith
    have h5 : E0 ≤ E0 * (1 + |y| ^ 1) := by
      rw [pow_one]; nlinarith [abs_nonneg y, show 0 ≤ E0 by positivity [gaussZ_pos]]
    linarith
  have hdiff_imp : ImpIntegrable (fun y => (gaussExpect1D (fun x => K (x, y)) - target y) * gaussPdf y) := by
    have h := hasImpInt_sub (hasImpInt_impInt houter_imp) (hasImpInt_impInt htarget_imp)
    exact ⟨_, hasImpInt_congr (fun y => by ring) h⟩
  have hconst_imp : ImpIntegrable (fun y => (ε / 2 + B * δ / (Real.sqrt 3 * gaussZ)) * gaussPdf y) :=
    ⟨_, hasImpInt_const_mul _ hasImpInt_gaussPdf⟩
  have hres := abs_gaussExpect1D_le hdiff_imp hconst_imp hinner_err
  rw [gaussExpect1D_sub houter_imp htarget_imp, htarget_val, gaussExpect1D_const] at hres
  have hval : B * δ / (Real.sqrt 3 * gaussZ) = ε / 4 := by
    dsimp only [δ]; field_simp [hB.ne', hs3.ne', gaussZ_pos.ne']
  linarith

/-- Key numerical inequality for Counterexample A: `25 √3 / (6 Z_G²) > 1` (since `Z_G² < 7` and `42² = 1764 < 1875`). -/
lemma counterexampleA_ratio_gt_one : 1 < 25 * Real.sqrt 3 / (6 * gaussZ ^ 2) := by
  have hZ2 : gaussZ ^ 2 < 7 := gaussZ_sq_lt_seven
  have hZpos : 0 < gaussZ ^ 2 := sq_pos_of_pos gaussZ_pos
  rw [one_lt_div (by positivity)]
  have h1 : (6 * gaussZ ^ 2) ^ 2 < (25 * Real.sqrt 3) ^ 2 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h6 : 6 * gaussZ ^ 2 < 42 := by linarith
    have hsq : (6 * gaussZ ^ 2) ^ 2 < 42 ^ 2 := by nlinarith
    have hrhs : (25 * Real.sqrt 3) ^ 2 = 1875 := by
      calc (25 * Real.sqrt 3) ^ 2 = 625 * Real.sqrt 3 ^ 2 := by ring
        _ = 625 * 3 := by rw [hs3]
        _ = 1875 := by norm_num
    linarith
  have hs3_nn : 0 ≤ 25 * Real.sqrt 3 := by positivity
  nlinarith [sq_nonneg (6 * gaussZ ^ 2), sq_nonneg (25 * Real.sqrt 3)]

/-- Key numerical inequality for strictly PD Counterexample B (`O_I`): `50 √3 / (7 Z_G²) > 1`. -/
lemma counterexampleB_ratio_gt_one : 1 < 50 * Real.sqrt 3 / (7 * gaussZ ^ 2) := by
  have hZ2 : gaussZ ^ 2 < 7 := gaussZ_sq_lt_seven
  have hZpos : 0 < gaussZ ^ 2 := sq_pos_of_pos gaussZ_pos
  rw [one_lt_div (by positivity)]
  have hs3 : 1 < Real.sqrt 3 := by
    have h : (1 : ℝ) ^ 2 < Real.sqrt 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  nlinarith

end GaussianExpectation

/-! ## Section 6: Exact Faithful Formalization of the Problem Statement -/

section ProblemDefinitions

/-! ### 6.1 Improper Integrals on `(-∞, B]` and Borel Probability Laws (`ProbLaw`) -/

/-- Improper integral on `(-∞, B]`: `∫_{-∞}^B f(t) dt = lim_{R → ∞} ∫_{B - R}^B f(t) dt`. -/
def HasImpIntIic (B : ℝ) (f : ℝ → ℝ) (I : ℝ) : Prop :=
  (∀ R : ℝ, 0 ≤ R → RIntegrable f (B - R) B) ∧
    Tendsto (fun R : ℝ => rInt (B - R) B f) atTop (𝓝 I)

def ImpIntegrableIic (B : ℝ) (f : ℝ → ℝ) : Prop := ∃ I : ℝ, HasImpIntIic B f I

noncomputable def impIntIic (B : ℝ) (f : ℝ → ℝ) : ℝ :=
  open Classical in
  if h : ImpIntegrableIic B f then Classical.choose h else 0

lemma hasImpIntIic_unique {B I J : ℝ} {f : ℝ → ℝ}
    (hI : HasImpIntIic B f I) (hJ : HasImpIntIic B f J) : I = J :=
  tendsto_nhds_unique hI.2 hJ.2

lemma hasImpIntIic_impIntIic {B : ℝ} {f : ℝ → ℝ} (h : ImpIntegrableIic B f) :
    HasImpIntIic B f (impIntIic B f) := by
  classical
  simp only [impIntIic, dif_pos h]
  exact Classical.choose_spec h

lemma impIntIic_eq_of_hasImpIntIic {B I : ℝ} {f : ℝ → ℝ} (h : HasImpIntIic B f I) :
    impIntIic B f = I :=
  hasImpIntIic_unique (hasImpIntIic_impIntIic ⟨I, h⟩) h

lemma hasImpIntIic_of_tail_inv_sq {B M : ℝ} {f : ℝ → ℝ} (hM : 0 ≤ M)
    (hint : ∀ a b : ℝ, a ≤ b → b ≤ B → RIntegrable f a b)
    (hadd : ∀ a c b : ℝ, a ≤ c → c ≤ b → b ≤ B → rInt a c f + rInt c b f = rInt a b f)
    (htail : ∀ t : ℝ, t ≤ B - 1 → |f t| ≤ M / (B - t) ^ 2) :
    ImpIntegrableIic B f ∧ ∀ R : ℝ, 1 ≤ R → |impIntIic B f - rInt (B - R) B f| ≤ M / R := by
  -- Reduce to HasImpIntIci 0 on g(u) = f(B - u) with tail M / u^2
  have hdiff_bd : ∀ R₁ R₂ : ℝ, 1 ≤ R₁ → R₁ ≤ R₂ →
      |rInt (B - R₂) B f - rInt (B - R₁) B f| ≤ M / R₁ := by
    intro R₁ R₂ hR₁ hR₁₂
    have hsplit := hadd (B - R₂) (B - R₁) B (by linarith) (by linarith) le_rfl
    have heq : rInt (B - R₂) B f - rInt (B - R₁) B f = rInt (B - R₂) (B - R₁) f := by linarith
    rw [heq]
    have hinv_deriv : ∀ t ∈ Set.Ioo (B - R₂) (B - R₁),
        HasDerivAt (fun s => M / (B - s)) (M / (B - t) ^ 2) t := fun t ht => by
      have hne : B - t ≠ 0 := by linarith [ht.2]
      have hlin : HasDerivAt (fun s : ℝ => B - s) (-1) t := by
        simpa using hasDerivAt_sub_real (hasDerivAt_const t B) (hasDerivAt_id t)
      have hni := (hasDerivAt_neg_inv hne).comp t hlin
      have hmul := hasDerivAt_const_mul_real M hni
      have hfn : (fun s : ℝ => M * -((B - s)⁻¹)) = fun s => -(M / (B - s)) := by
        ext s; rw [div_eq_mul_inv]; ring
      -- Simpler: derivative of M * (B - s)⁻¹ is M / (B - t)^2 via neg_real of hmul!
      have hneg := hasDerivAt_neg_real hmul
      convert hneg using 1
      · ext s; simp [Function.comp_apply, div_eq_mul_inv]
      · simp [div_eq_mul_inv]
    have hfc_inv : ContinuousOn (fun s => M / (B - s) ^ 2) (Set.Icc (B - R₂) (B - R₁)) :=
      continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
        (fun s hs => ne_of_gt (sq_pos_of_pos (by linarith [hs.2])))
    have hFc_inv : ContinuousOn (fun s => M / (B - s)) (Set.Icc (B - R₂) (B - R₁)) :=
      continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun s hs => by linarith [hs.2])
    have hftc := hasRInt_of_hasDerivAt (by linarith : B - R₂ ≤ B - R₁) hfc_inv hFc_inv hinv_deriv
    have hbd := abs_hasRInt_le_of_le (a := B - R₂) (b := B - R₁) (by linarith)
      (hasRInt_rInt (hint (B - R₂) (B - R₁) (by linarith) (by linarith))) hftc
      (fun t ht => htail t (by linarith [ht.2]))
    have hval : M / (B - (B - R₁)) - M / (B - (B - R₂)) = M / R₁ - M / R₂ := by
      have h1 : B - (B - R₁) = R₁ := by ring
      have h2 : B - (B - R₂) = R₂ := by ring
      rw [h1, h2]
    have hnn : 0 ≤ M / R₂ := div_nonneg hM (by linarith)
    linarith
  have hcauchy : CauchySeq (fun n : ℕ => rInt (B - ((n : ℝ) + 1)) B f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hle : ∀ a b : ℕ, N ≤ a → a ≤ b →
        |rInt (B - ((b : ℝ) + 1)) B f - rInt (B - ((a : ℝ) + 1)) B f| < ε := by
      intro a b ha hab
      have h1 := hdiff_bd ((a : ℝ) + 1) ((b : ℝ) + 1)
        (by linarith [show (0 : ℝ) ≤ (a : ℝ) from Nat.cast_nonneg a])
        (by exact_mod_cast Nat.add_le_add_right hab 1)
      have hlt : M / ((a : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hN' : M < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        have ha' : (N : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr ha
        nlinarith
      exact h1.trans_lt hlt
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact hle m n hm hmn
    · exact hle n m hn hnm
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hreal_lim : Tendsto (fun R : ℝ => rInt (B - R) B f) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨N₁, hN₁⟩ := hL (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * M / ε)
    refine ⟨(max (N₁ + 1) (N₂ + 1) : ℕ), fun R hR => ?_⟩
    set n : ℕ := Nat.floor R
    have hmax_le : (max (N₁ + 1) (N₂ + 1) : ℕ) ≤ n := Nat.le_floor hR
    have hn_ge1 : 1 ≤ n := by omega
    have hR_ge_n : (n : ℝ) ≤ R := Nat.floor_le (by linarith [show (0 : ℝ) ≤ (max (N₁ + 1) (N₂ + 1) : ℕ) from Nat.cast_nonneg _])
    have hn_eq : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn_ge1, Nat.cast_one]; ring
    have hb1 := hdiff_bd (n : ℝ) R (by exact_mod_cast hn_ge1) hR_ge_n
    have hb2 : |rInt (B - (n : ℝ)) B f - L| < ε / 2 := by
      have h := hN₁ (n - 1) (by omega)
      rw [Real.dist_eq, hn_eq] at h; exact h
    have hb1_lt : M / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
      have hN2' : 2 * M < (N₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₂
      have hn2 : (N₂ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₂ < n)
      nlinarith
    rw [Real.dist_eq]
    have htri := abs_sub_le (rInt (B - R) B f) (rInt (B - (n : ℝ)) B f) L
    linarith
  have himp : HasImpIntIic B f L := ⟨fun R hR => hint (B - R) B (by linarith) le_rfl, hreal_lim⟩
  refine ⟨⟨L, himp⟩, fun R hR => ?_⟩
  rw [impIntIic_eq_of_hasImpIntIic himp]
  have ht := continuous_abs.continuousAt.tendsto.comp (hreal_lim.sub (tendsto_const_nhds (x := rInt (B - R) B f)))
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop R] with R₂ hR₂
  exact hdiff_bd R R₂ hR hR₂

/-- A Borel probability law on `ℝ`, uniquely identified by its right-continuous cumulative
distribution function `F : ℝ → ℝ` (`F(t) = ν((-∞, t])`). -/
structure ProbLaw where
  cdf : ℝ → ℝ
  mono : Monotone cdf
  right_cont : ∀ x : ℝ, ContinuousWithinAt cdf (Set.Ici x) x
  tendsto_bot : Tendsto cdf atBot (𝓝 0)
  tendsto_top : Tendsto cdf atTop (𝓝 1)

lemma ProbLaw.ext_iff {F G : ProbLaw} : F = G ↔ F.cdf = G.cdf := by
  cases F; cases G; simp

lemma ProbLaw.cdf_nonneg (F : ProbLaw) (x : ℝ) : 0 ≤ F.cdf x :=
  le_of_tendsto F.tendsto_bot ((eventually_le_atBot x).mono fun _ ht => F.mono ht)

lemma ProbLaw.cdf_le_one (F : ProbLaw) (x : ℝ) : F.cdf x ≤ 1 :=
  ge_of_tendsto F.tendsto_top ((eventually_ge_atTop x).mono fun _ ht => F.mono ht)

/-- Topological support of a Borel probability law `ν` with CDF `F`:
`x ∈ supp(ν) ↔ ∀ ε > 0, F(x - ε) < F(x + ε)`. -/
def ProbLaw.support (F : ProbLaw) : Set ℝ :=
  {x : ℝ | ∀ ε > 0, F.cdf (x - ε) < F.cdf (x + ε)}

/-- If `[a, b]` is disjoint from `F.support`, then `F.cdf` is constant on `[a, b]`. -/
lemma ProbLaw.cdf_eq_of_disjoint_support (F : ProbLaw) {a b : ℝ} (hab : a ≤ b)
    (hdisj : ∀ x ∈ Set.Icc a b, x ∉ F.support) : F.cdf a = F.cdf b := by
  have hloc : ∀ x ∈ Set.Icc a b, ∃ ε > 0, F.cdf (x - ε) = F.cdf (x + ε) := by
    intro x hx
    have hnot := hdisj x hx
    simp only [ProbLaw.support, Set.mem_setOf_eq, not_forall, not_lt] at hnot
    obtain ⟨ε, hε, hle⟩ := hnot
    exact ⟨ε, hε, le_antisymm (F.mono (by linarith)) hle⟩
  choose ε hε hε_eq using fun x : Set.Icc a b => hloc x.1 x.2
  have hcov : Set.Icc a b ⊆ ⋃ x : Set.Icc a b, Set.Ioo (x.1 - ε x) (x.1 + ε x) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by linarith [hε ⟨x, hx⟩], by linarith [hε ⟨x, hx⟩]⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun x : Set.Icc a b => Set.Ioo (x.1 - ε x) (x.1 + ε x))
    (fun x => isOpen_Ioo) hcov
  -- Show S := {t ∈ [a, b] | F.cdf t = F.cdf a} has sSup = b and contains b
  let S : Set ℝ := {t ∈ Set.Icc a b | F.cdf t = F.cdf a}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  set c : ℝ := sSup S
  have hc_mem : c ∈ Set.Icc a b :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, hab⟩, rfl⟩, csSup_le hS_ne fun t ht => ht.1.2⟩
  obtain ⟨xi, _, hxi⟩ := Set.mem_iUnion₂.mp (hs hc_mem)
  -- Since c ∈ (xi - ε xi, xi + ε xi), there is t ∈ S inside (xi - ε xi, c]
  have hlt_c : xi.1 - ε xi < c := hxi.1
  obtain ⟨t, htS, htl⟩ := exists_lt_of_lt_csSup hS_ne hlt_c
  have ht_le_c : t ≤ c := le_csSup hS_bdd htS
  have hconst_xi : ∀ u ∈ Set.Icc (xi.1 - ε xi) (xi.1 + ε xi), F.cdf u = F.cdf (xi.1 - ε xi) := fun u hu =>
    le_antisymm ((F.mono hu.2).trans_eq (hε_eq xi).symm) (F.mono hu.1)
  have hFa_eq : F.cdf a = F.cdf (xi.1 - ε xi) := by
    rw [← htS.2]
    exact hconst_xi t ⟨htl.le, ht_le_c.trans hxi.2.le⟩
  have hc_eq_b : c = b := by
    by_contra hne
    have hcb : c < b := lt_of_le_of_ne hc_mem.2 hne
    set c' := min b ((c + (xi.1 + ε xi)) / 2)
    have hc_lt_c' : c < c' := lt_min hcb (by linarith [hxi.2])
    have hc'_mem : c' ∈ S := by
      refine ⟨⟨hc_mem.1.trans hc_lt_c'.le, min_le_left _ _⟩, ?_⟩
      have h1 : c' ≤ xi.1 + ε xi := (min_le_right _ _).trans (by linarith [hxi.2])
      rw [hconst_xi c' ⟨hxi.1.le.trans hc_lt_c'.le, h1⟩, hFa_eq]
    exact not_lt.mpr (le_csSup hS_bdd hc'_mem) hc_lt_c'
  have hFb : F.cdf b = F.cdf (xi.1 - ε xi) :=
    (congrArg F.cdf hc_eq_b.symm).trans (hconst_xi c ⟨hxi.1.le, hxi.2.le⟩)
  rw [hFa_eq, hFb]

lemma ProbLaw.support_nonempty (F : ProbLaw) : F.support.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hconst : ∀ a b : ℝ, a ≤ b → F.cdf a = F.cdf b := fun a b hab =>
    F.cdf_eq_of_disjoint_support hab (fun x _ hx => by rw [hemp] at hx; exact hx)
  have hall : ∀ x : ℝ, F.cdf x = F.cdf 0 := fun x => by
    rcases le_total x 0 with h | h
    · exact hconst x 0 h
    · exact (hconst 0 x h).symm
  have h0 : F.cdf 0 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (hall x).symm) F.tendsto_bot
  have h1 : F.cdf 0 = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (hall x).symm) F.tendsto_top
  linarith

lemma ProbLaw.cdf_eq_one_of_gt_sSup (F : ProbLaw) (hbdd : BddAbove F.support)
    {x : ℝ} (hx : sSup F.support < x) : F.cdf x = 1 := by
  have hconst : ∀ y : ℝ, x ≤ y → F.cdf y = F.cdf x := fun y hy =>
    (F.cdf_eq_of_disjoint_support hy fun t ht ht_mem =>
      not_lt.mpr (le_csSup hbdd ht_mem) (hx.trans_le ht.1)).symm
  have hlim : Tendsto F.cdf atTop (𝓝 (F.cdf x)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop x).mono fun y hy => (hconst y hy).symm)
  exact tendsto_nhds_unique hlim F.tendsto_top

lemma ProbLaw.cdf_eq_zero_of_lt_sInf (F : ProbLaw) (hbdd : BddBelow F.support)
    {x : ℝ} (hx : x < sInf F.support) : F.cdf x = 0 := by
  have hconst : ∀ y : ℝ, y ≤ x → F.cdf y = F.cdf x := fun y hy =>
    F.cdf_eq_of_disjoint_support hy fun t ht ht_mem =>
      not_lt.mpr (csInf_le hbdd ht_mem) (ht.2.trans_lt hx)
  have hlim : Tendsto F.cdf atBot (𝓝 (F.cdf x)) :=
    tendsto_const_nhds.congr' ((eventually_le_atBot x).mono fun y hy => (hconst y hy).symm)
  exact tendsto_nhds_unique hlim F.tendsto_bot

lemma ProbLaw.not_mem_support_of_const_Icc (F : ProbLaw) {a b x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hconst : F.cdf a = F.cdf b) : x ∉ F.support := by
  intro hmem
  set ε : ℝ := min (x - a) (b - x)
  have hε : 0 < ε := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
  have h1 : F.cdf a ≤ F.cdf (x - ε) := F.mono (by linarith [min_le_left (x - a) (b - x)])
  have h2 : F.cdf (x + ε) ≤ F.cdf b := F.mono (by linarith [min_le_right (x - a) (b - x)])
  linarith [hmem ε hε]

/-- Complex Stieltjes transform `S_ν(z) = ∫ (λ - z)⁻¹ dν(λ) = ∫ F(λ) / (λ - z)² dλ` for `z ∈ ℂ⁺`. -/
noncomputable def ProbLaw.stieltjes (F : ProbLaw) (z : Cx) : Cx :=
  ⟨impInt (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.re),
   impInt (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.im)⟩

/-- Real-axis Stieltjes transform `S_ν(x) = ∫ (λ - x)⁻¹ dν(λ)` for `x > sup supp(ν)` via IBP at
`B = (sup supp(ν) + x) / 2`. -/
noncomputable def ProbLaw.stieltjesReal (F : ProbLaw) (x : ℝ) : ℝ :=
  let B := (sSup F.support + x) / 2
  (B - x)⁻¹ + impIntIic B (fun t => F.cdf t / (t - x) ^ 2)

/-- Independence of the integration-by-parts cutoff `B ∈ (sup supp(ν), x)` in `stieltjesReal`. -/
lemma ProbLaw.stieltjesReal_eq_at_cutoff (F : ProbLaw) (hbdd : BddAbove F.support)
    {x B : ℝ} (hB1 : sSup F.support < B) (hB2 : B < x) :
    F.stieltjesReal x = (B - x)⁻¹ + impIntIic B (fun t => F.cdf t / (t - x) ^ 2) := by
  have hint_fn : ∀ B' : ℝ, B' < x →
      ImpIntegrableIic B' (fun t => F.cdf t / (t - x) ^ 2) := fun B' hB' => by
    have hcont : ContinuousOn (fun t : ℝ => (t - x) ^ 2) (Set.Iic B') :=
      (continuousOn_id.sub continuousOn_const).pow 2
    have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Iic B') :=
      hcont.inv₀ fun t ht => ne_of_gt (sq_pos_of_neg (by linarith [Set.mem_Iic.mp ht]))
    have hrew : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
      ext t; rw [div_eq_mul_inv]
    rw [hrew]
    refine (hasImpIntIic_of_tail_inv_sq (B := B') (M := 1) zero_le_one
      (fun a b hab hbB => rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _)
        (hinv_c.mono fun t ht => ht.2.trans hbB))
      (fun a c b hac hcb hbB => rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (F.mono.monotoneOn _)
        (hinv_c.mono fun t ht => ht.2.trans hbB))
      (fun t ht => by
        rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t), abs_of_pos (inv_pos.mpr
          (sq_pos_of_neg (by linarith)))]
        have hle1 : F.cdf t ≤ 1 := F.cdf_le_one t
        have hsq : (B' - t) ^ 2 ≤ (t - x) ^ 2 := by nlinarith
        have hpos : 0 < (B' - t) ^ 2 := by nlinarith
        calc F.cdf t * ((t - x) ^ 2)⁻¹ ≤ 1 * ((t - x) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = 1 / (t - x) ^ 2 := by rw [one_mul, one_div]
          _ ≤ 1 / (B' - t) ^ 2 := div_le_div_of_nonneg_left zero_le_one hpos hsq)).1
  have hshift : ∀ B₁ B₂ : ℝ, sSup F.support < B₁ → B₁ ≤ B₂ → B₂ < x →
      (B₁ - x)⁻¹ + impIntIic B₁ (fun t => F.cdf t / (t - x) ^ 2) =
        (B₂ - x)⁻¹ + impIntIic B₂ (fun t => F.cdf t / (t - x) ^ 2) := by
    intro B₁ B₂ h1 h12 h2
    have hseg : HasRInt (fun t => F.cdf t / (t - x) ^ 2) B₁ B₂ ((B₁ - x)⁻¹ - (B₂ - x)⁻¹) := by
      have hderiv : ∀ t ∈ Set.Ioo B₁ B₂, HasDerivAt (fun s => -(s - x)⁻¹) ((t - x) ^ 2)⁻¹ t := fun t ht => by
        have hne : t - x ≠ 0 := by linarith [ht.2]
        have hsub : HasDerivAt (fun s : ℝ => s - x) 1 t := by
          simpa using hasDerivAt_sub_real (hasDerivAt_id t) (hasDerivAt_const t x)
        have hcomp := (hasDerivAt_neg_inv hne).comp t hsub
        simpa [Function.comp_apply] using hcomp
      have hfc : ContinuousOn (fun s => ((s - x) ^ 2)⁻¹) (Set.Icc B₁ B₂) :=
        ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun s hs => by
          dsimp only [id]; exact ne_of_gt (sq_pos_of_neg (by linarith [hs.2]))
      have hFc : ContinuousOn (fun s => -(s - x)⁻¹) (Set.Icc B₁ B₂) :=
        ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs => by dsimp only [id]; linarith [hs.2]).neg
      have hftc := hasRInt_of_hasDerivAt h12 hfc hFc hderiv
      refine hasRInt_congr h12 (fun t ht => ?_) (by convert hftc using 1; ring)
      rw [F.cdf_eq_one_of_gt_sSup hbdd (h1.trans ht.1), one_div]
    -- Relate impIntIic B₂ to impIntIic B₁ + rInt B₁ B₂
    have hi1 := hasImpIntIic_impIntIic (hint_fn B₁ (h12.trans_lt h2))
    have hi2 := hasImpIntIic_impIntIic (hint_fn B₂ h2)
    have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Iic B₂) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht => by
        dsimp only [id]; exact ne_of_gt (sq_pos_of_neg (by linarith [Set.mem_Iic.mp ht]))
    have hlim_sum : Tendsto (fun R : ℝ => rInt (B₂ - R) B₂ (fun t => F.cdf t / (t - x) ^ 2))
        atTop (𝓝 (impIntIic B₁ (fun t => F.cdf t / (t - x) ^ 2) + ((B₁ - x)⁻¹ - (B₂ - x)⁻¹))) := by
      have hshift_lim : Tendsto (fun R : ℝ => rInt (B₁ - (R - (B₂ - B₁))) B₁ (fun t => F.cdf t / (t - x) ^ 2) +
          ((B₁ - x)⁻¹ - (B₂ - x)⁻¹)) atTop
          (𝓝 (impIntIic B₁ (fun t => F.cdf t / (t - x) ^ 2) + ((B₁ - x)⁻¹ - (B₂ - x)⁻¹))) := by
        have harg : Tendsto (fun R : ℝ => R - (B₂ - B₁)) atTop atTop := by
          have hrew : (fun R : ℝ => R - (B₂ - B₁)) = fun R => R + (-(B₂ - B₁)) := by ext R; ring
          rw [hrew]; exact tendsto_id.atTop_add tendsto_const_nhds
        exact (hi1.2.comp harg).add tendsto_const_nhds
      refine hshift_lim.congr' ?_
      filter_upwards [eventually_ge_atTop (B₂ - B₁)] with R hR
      have hrew : B₁ - (R - (B₂ - B₁)) = B₂ - R := by ring
      rw [hrew]
      have hfn_eq : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
        ext t; rw [div_eq_mul_inv]
      have hadd_eq : rInt (B₂ - R) B₁ (fun t => F.cdf t / (t - x) ^ 2) +
          rInt B₁ B₂ (fun t => F.cdf t / (t - x) ^ 2) =
          rInt (B₂ - R) B₂ (fun t => F.cdf t / (t - x) ^ 2) := by
        rw [hfn_eq]
        exact rInt_add_adjacent_of_mono_mul_continuousOn (by linarith) h12 (F.mono.monotoneOn _)
          (hinv_c.mono fun t ht => ht.2)
      rw [rInt_eq_of_hasRInt hseg] at hadd_eq
      exact hadd_eq
    have heq_lim := tendsto_nhds_unique hi2.2 hlim_sum
    linarith
  set B₀ := (sSup F.support + x) / 2
  have hB₀1 : sSup F.support < B₀ := by dsimp only [B₀]; linarith
  have hB₀2 : B₀ < x := by dsimp only [B₀]; linarith
  unfold ProbLaw.stieltjesReal
  rcases le_total B₀ B with h | h
  · exact hshift B₀ B hB₀1 h hB2
  · exact (hshift B B₀ hB1 h hB₀2).symm

/-- `stieltjesReal` is strictly negative for `x > sup supp(ν)`. -/
lemma ProbLaw.stieltjesReal_neg (F : ProbLaw) (_hbdd : BddAbove F.support)
    {x : ℝ} (hx : sSup F.support < x) : F.stieltjesReal x < 0 := by
  set B := (sSup F.support + x) / 2
  have hB1 : sSup F.support < B := by dsimp only [B]; linarith
  have hB2 : B < x := by dsimp only [B]; linarith
  -- Pick A < B with F.cdf A ≤ 1/2
  have hbot : ∀ᶠ t in atBot, |F.cdf t - 0| < (1 / 2 : ℝ) :=
    (Metric.tendsto_nhds.mp F.tendsto_bot) (1 / 2) (by norm_num)
  rw [Filter.eventually_atBot] at hbot
  obtain ⟨A₀, hA₀⟩ := hbot
  set A : ℝ := min A₀ (B - 1)
  have hAB : A < B := (min_le_right _ _).trans_lt (by linarith)
  have hFA : F.cdf A ≤ 1 / 2 := by
    have h := hA₀ A (min_le_left _ _)
    rw [sub_zero, abs_of_nonneg (F.cdf_nonneg A)] at h
    exact h.le
  have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Iic B) :=
    ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht => by
      dsimp only [id]; exact ne_of_gt (sq_pos_of_neg (by linarith [Set.mem_Iic.mp ht]))
  have hftc_inv : ∀ u v : ℝ, u ≤ v → v ≤ B →
      HasRInt (fun t => ((t - x) ^ 2)⁻¹) u v ((u - x)⁻¹ - (v - x)⁻¹) := fun u v huv hvB => by
    have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt (fun s => -(s - x)⁻¹) ((t - x) ^ 2)⁻¹ t := fun t ht => by
      have hne : t - x ≠ 0 := by linarith [ht.2]
      have hsub : HasDerivAt (fun s : ℝ => s - x) 1 t := by
        simpa using hasDerivAt_sub_real (hasDerivAt_id t) (hasDerivAt_const t x)
      simpa [Function.comp_apply] using (hasDerivAt_neg_inv hne).comp t hsub
    have hFc : ContinuousOn (fun s => -(s - x)⁻¹) (Set.Icc u v) :=
      ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs => by dsimp only [id]; linarith [hs.2]).neg
    have h := hasRInt_of_hasDerivAt huv (hinv_c.mono fun t ht => ht.2.trans hvB) hFc hderiv
    convert h using 1; ring
  -- Bound rInt (B - R) B ≤ (1/2) * (A - x)⁻¹ - (B - x)⁻¹ for large R
  have hR_le : ∀ R : ℝ, B - A + 1 ≤ R →
      rInt (B - R) B (fun t => F.cdf t / (t - x) ^ 2) ≤
        ((1 / 2 : ℝ) * (A - x)⁻¹ - (B - x)⁻¹) + (1 / 2 : ℝ) * (B - R - x)⁻¹ := by
    intro R hR
    have h1 : B - R ≤ A := by linarith
    have hfn_eq : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
      ext t; rw [div_eq_mul_inv]
    have hsplit : rInt (B - R) A (fun t => F.cdf t / (t - x) ^ 2) +
        rInt A B (fun t => F.cdf t / (t - x) ^ 2) =
        rInt (B - R) B (fun t => F.cdf t / (t - x) ^ 2) := by
      rw [hfn_eq]
      exact rInt_add_adjacent_of_mono_mul_continuousOn h1 hAB.le (F.mono.monotoneOn _)
        (hinv_c.mono fun t ht => ht.2)
    have hleft : rInt (B - R) A (fun t => F.cdf t / (t - x) ^ 2) ≤
        (1 / 2 : ℝ) * ((B - R - x)⁻¹ - (A - x)⁻¹) := by
      have hint_l : RIntegrable (fun t => F.cdf t / (t - x) ^ 2) (B - R) A := by
        rw [hfn_eq]
        exact rIntegrable_mono_mul_continuousOn h1 (F.mono.monotoneOn _)
          (hinv_c.mono fun t ht => ht.2.trans hAB.le)
      exact hasRInt_mono h1 (hasRInt_rInt hint_l)
        (hasRInt_const_mul (1 / 2 : ℝ) (hftc_inv (B - R) A h1 hAB.le))
        (fun t ht => by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right ((F.mono ht.2).trans hFA) (by positivity))
    have hright : rInt A B (fun t => F.cdf t / (t - x) ^ 2) ≤ (A - x)⁻¹ - (B - x)⁻¹ := by
      have hint_r : RIntegrable (fun t => F.cdf t / (t - x) ^ 2) A B := by
        rw [hfn_eq]
        exact rIntegrable_mono_mul_continuousOn hAB.le (F.mono.monotoneOn _)
          (hinv_c.mono fun t ht => ht.2)
      exact hasRInt_mono hAB.le (hasRInt_rInt hint_r) (hftc_inv A B hAB.le le_rfl)
        (fun t _ => by
          rw [div_eq_mul_inv]
          calc F.cdf t * ((t - x) ^ 2)⁻¹ ≤ 1 * ((t - x) ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right (F.cdf_le_one t) (by positivity)
            _ = ((t - x) ^ 2)⁻¹ := one_mul _)
    linarith
  -- Pass R → ∞: (B - R - x)⁻¹ → 0, hence impIntIic B ≤ (1/2) * (A - x)⁻¹ - (B - x)⁻¹
  have hi : ImpIntegrableIic B (fun t => F.cdf t / (t - x) ^ 2) := by
    have hrew : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
      ext t; rw [div_eq_mul_inv]
    rw [hrew]
    exact (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
      (fun a b hab hbB => rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _)
        (hinv_c.mono fun t ht => ht.2.trans hbB))
      (fun a c b hac hcb hbB => rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (F.mono.monotoneOn _)
        (hinv_c.mono fun t ht => ht.2.trans hbB))
      (fun t ht => by
        rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t), abs_of_pos (inv_pos.mpr
          (sq_pos_of_neg (by linarith)))]
        have hsq : (B - t) ^ 2 ≤ (t - x) ^ 2 := by nlinarith
        have hpos : 0 < (B - t) ^ 2 := by nlinarith
        calc F.cdf t * ((t - x) ^ 2)⁻¹ ≤ 1 * ((t - x) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (F.cdf_le_one t) (by positivity)
          _ = 1 / (t - x) ^ 2 := by rw [one_mul, one_div]
          _ ≤ 1 / (B - t) ^ 2 := div_le_div_of_nonneg_left zero_le_one hpos hsq)).1
  have hrhs_lim : Tendsto (fun R : ℝ => ((1 / 2 : ℝ) * (A - x)⁻¹ - (B - x)⁻¹) + (1 / 2 : ℝ) * (B - R - x)⁻¹)
      atTop (𝓝 ((1 / 2 : ℝ) * (A - x)⁻¹ - (B - x)⁻¹)) := by
    have h0 : Tendsto (fun R : ℝ => (B - R - x)⁻¹) atTop (𝓝 0) := by
      have hneg : Tendsto (fun R : ℝ => -(B - R - x)) atTop atTop := by
        have hrew : (fun R : ℝ => -(B - R - x)) = fun R => R + (x - B) := by ext R; ring
        rw [hrew]; exact tendsto_id.atTop_add tendsto_const_nhds
      have hinv := (tendsto_inv_atTop_zero.comp hneg).neg
      simp only [neg_zero] at hinv
      exact hinv.congr fun R => by
        simp only [Function.comp_apply]
        rw [← inv_neg]; congr 1; ring
    simpa using tendsto_const_nhds.add (h0.const_mul (1 / 2 : ℝ))
  have hlim_le := le_of_tendsto_of_tendsto (hasImpIntIic_impIntIic hi).2 hrhs_lim
    ((eventually_ge_atTop (B - A + 1)).mono hR_le)
  have hAx_neg : (A - x)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
  rw [ProbLaw.stieltjesReal]
  dsimp only [B] at hlim_le hAx_neg ⊢
  linarith

/-- For compactly supported laws (`supp(ν) ⊆ [A, B]`), `S_ν(x) = (A - x)⁻¹ - ∫_A^B (1 - F(t))/(t - x)² dt`. -/
lemma ProbLaw.stieltjesReal_compact_formula (F : ProbLaw) (hbdd_above : BddAbove F.support)
    (hbdd_below : BddBelow F.support) {A B x : ℝ}
    (hA : A < sInf F.support) (hB : sSup F.support < B) (hBx : B < x) :
    F.stieltjesReal x = (A - x)⁻¹ - rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2) := by
  have hAB : A ≤ B := by
    obtain ⟨s₀, hs₀⟩ := F.support_nonempty
    exact (hA.trans_le (csInf_le hbdd_below hs₀)).le.trans ((le_csSup hbdd_above hs₀).trans_lt hB).le
  rw [F.stieltjesReal_eq_at_cutoff hbdd_above hB hBx]
  have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Iic B) :=
    ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht => by
      dsimp only [id]; exact ne_of_gt (sq_pos_of_neg (by linarith [Set.mem_Iic.mp ht]))
  -- impIntIic B equals rInt A B because F.cdf t = 0 for t ≤ A
  have hi_eq : impIntIic B (fun t => F.cdf t / (t - x) ^ 2) = rInt A B (fun t => F.cdf t / (t - x) ^ 2) := by
    have hfn_eq : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
      ext t; rw [div_eq_mul_inv]
    have hhas : HasImpIntIic B (fun t => F.cdf t / (t - x) ^ 2) (rInt A B (fun t => F.cdf t / (t - x) ^ 2)) := by
      refine ⟨fun R hR => ?_, ?_⟩
      · rw [hfn_eq]
        exact rIntegrable_mono_mul_continuousOn (by linarith) (F.mono.monotoneOn _) (hinv_c.mono fun t ht => ht.2)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (B - A + 1)] with R hR
        have h1 : B - R ≤ A := by linarith
        have hsplit : rInt (B - R) A (fun t => F.cdf t / (t - x) ^ 2) +
            rInt A B (fun t => F.cdf t / (t - x) ^ 2) =
            rInt (B - R) B (fun t => F.cdf t / (t - x) ^ 2) := by
          rw [hfn_eq]
          exact rInt_add_adjacent_of_mono_mul_continuousOn h1 hAB (F.mono.monotoneOn _) (hinv_c.mono fun t ht => ht.2)
        have hzero : rInt (B - R) A (fun t => F.cdf t / (t - x) ^ 2) = 0 := by
          have hz := hasRInt_congr (f := fun _ => (0 : ℝ)) (g := fun t => F.cdf t / (t - x) ^ 2) h1
            (fun t ht => by
              dsimp only
              rw [F.cdf_eq_zero_of_lt_sInf hbdd_below (ht.2.trans hA), zero_div])
            (hasRInt_const 0 (B - R) A)
          rw [zero_mul] at hz
          exact rInt_eq_of_hasRInt hz
        linarith
    exact impIntIic_eq_of_hasImpIntIic hhas
  rw [hi_eq]
  -- Split ∫_A^B F(t)/(t-x)² = ∫_A^B 1/(t-x)² - ∫_A^B (1 - F(t))/(t-x)²
  have hftc : HasRInt (fun t => ((t - x) ^ 2)⁻¹) A B ((A - x)⁻¹ - (B - x)⁻¹) := by
    have hderiv : ∀ t ∈ Set.Ioo A B, HasDerivAt (fun s => -(s - x)⁻¹) ((t - x) ^ 2)⁻¹ t := fun t ht => by
      have hne : t - x ≠ 0 := by linarith [ht.2]
      have hsub : HasDerivAt (fun s : ℝ => s - x) 1 t := by
        simpa using hasDerivAt_sub_real (hasDerivAt_id t) (hasDerivAt_const t x)
      simpa [Function.comp_apply] using (hasDerivAt_neg_inv hne).comp t hsub
    have hFc : ContinuousOn (fun s => -(s - x)⁻¹) (Set.Icc A B) :=
      ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs => by dsimp only [id]; linarith [hs.2]).neg
    have h := hasRInt_of_hasDerivAt hAB (hinv_c.mono fun t ht => ht.2) hFc hderiv
    convert h using 1; ring
  have hF_int : RIntegrable (fun t => F.cdf t / (t - x) ^ 2) A B := by
    have hfn_eq : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
      ext t; rw [div_eq_mul_inv]
    rw [hfn_eq]
    exact rIntegrable_mono_mul_continuousOn hAB (F.mono.monotoneOn _) (hinv_c.mono fun t ht => ht.2)
  have hsub := hasRInt_sub hftc (hasRInt_rInt hF_int)
  have hcongr : HasRInt (fun t => (1 - F.cdf t) / (t - x) ^ 2) A B
      (((A - x)⁻¹ - (B - x)⁻¹) - rInt A B (fun t => F.cdf t / (t - x) ^ 2)) :=
    hasRInt_congr hAB (fun t _ => by rw [div_eq_mul_inv, div_eq_mul_inv]; ring) hsub
  have heq := rInt_eq_of_hasRInt hcongr
  linarith

/-- For compactly supported laws, `S_ν(x)` is strictly increasing on `(sup supp(ν), ∞)`. -/
lemma ProbLaw.stieltjesReal_strictMono (F : ProbLaw) (hbdd_above : BddAbove F.support)
    (hbdd_below : BddBelow F.support) {x₁ x₂ : ℝ}
    (hx₁ : sSup F.support < x₁) (h12 : x₁ < x₂) :
    F.stieltjesReal x₁ < F.stieltjesReal x₂ := by
  set A := sInf F.support - 1
  set B := (sSup F.support + x₁) / 2
  have hA : A < sInf F.support := by dsimp only [A]; linarith
  have hB1 : sSup F.support < B := by dsimp only [B]; linarith
  have hB2 : B < x₁ := by dsimp only [B]; linarith
  have hAB : A ≤ B := by
    obtain ⟨s₀, hs₀⟩ := F.support_nonempty
    exact (hA.trans_le (csInf_le hbdd_below hs₀)).le.trans ((le_csSup hbdd_above hs₀).trans_lt hB1).le
  rw [F.stieltjesReal_compact_formula hbdd_above hbdd_below hA hB1 hB2,
    F.stieltjesReal_compact_formula hbdd_above hbdd_below hA hB1 (hB2.trans h12)]
  have hterm1 : (A - x₁)⁻¹ < (A - x₂)⁻¹ := by
    have h1 : x₁ - A < x₂ - A := by linarith
    have hpos1 : 0 < x₁ - A := by linarith
    have hinv : (x₂ - A)⁻¹ < (x₁ - A)⁻¹ := inv_strictAnti₀ hpos1 h1
    have hr1 : (A - x₁)⁻¹ = -(x₁ - A)⁻¹ := by rw [← inv_neg]; congr 1; ring
    have hr2 : (A - x₂)⁻¹ = -(x₂ - A)⁻¹ := by rw [← inv_neg]; congr 1; ring
    linarith
  -- Compare integrals: (1 - F(t)) / (t - x₂)² ≤ (1 - F(t)) / (t - x₁)²
  have hint_sub : ∀ x : ℝ, B < x → RIntegrable (fun t => (1 - F.cdf t) / (t - x) ^ 2) A B := fun x hBx => by
    have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Icc A B) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht => by
        dsimp only [id]; exact ne_of_gt (sq_pos_of_neg (by linarith [ht.2]))
    have h1 := rIntegrable_of_continuousOn hAB hinv_c
    have h2 : RIntegrable (fun t => F.cdf t * ((t - x) ^ 2)⁻¹) A B :=
      rIntegrable_mono_mul_continuousOn hAB (F.mono.monotoneOn _) hinv_c
    have hs := hasRInt_sub (hasRInt_rInt h1) (hasRInt_rInt h2)
    exact ⟨_, hasRInt_congr hAB (fun t _ => by rw [div_eq_mul_inv]; ring) hs⟩
  have hterm2 : rInt A B (fun t => (1 - F.cdf t) / (t - x₂) ^ 2) ≤
      rInt A B (fun t => (1 - F.cdf t) / (t - x₁) ^ 2) :=
    hasRInt_mono hAB (hasRInt_rInt (hint_sub x₂ (hB2.trans h12))) (hasRInt_rInt (hint_sub x₁ hB2))
      (fun t ht => by
        have hnn : 0 ≤ 1 - F.cdf t := sub_nonneg.mpr (F.cdf_le_one t)
        have hsq : (t - x₁) ^ 2 ≤ (t - x₂) ^ 2 := by nlinarith [ht.2]
        have hpos : 0 < (t - x₁) ^ 2 := by nlinarith [ht.2]
        exact div_le_div_of_nonneg_left hnn hpos hsq)
  linarith

/-! ### 6.2 Verbatim Mixture-Model, Effective Bulk Law, and Right-Outlier Definitions -/

/-- Matrix mode `M ∈ {H, I}` (Hessian vs. Fisher / information matrix). -/
inductive Mode : Type
  | H : Mode
  | I : Mode
  deriving DecidableEq

/-- Block column concatenation `(x, μ) ∈ ℝ^{d × (C + k)}`. -/
def joinCols {d C k : ℕ} (x : Matrix (Fin d) (Fin C) ℝ) (μ : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin (C + k)) ℝ :=
  fun r col =>
    if h : col.1 < C then x r ⟨col.1, h⟩
    else μ r ⟨col.1 - C, by omega⟩

/-- Feasibility of a summary Gram matrix `G ∈ ℝ^{(C+k)×(C+k)}`:
`G = (x, μ)ᵀ (x, μ)` for some ambient dimension `d` and `(x, μ)`. -/
def IsFeasibleGram {C k : ℕ} (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) : Prop :=
  ∃ (d : ℕ) (x : Matrix (Fin d) (Fin C) ℝ) (μ : Matrix (Fin d) (Fin k) ℝ),
    G = (joinCols x μ)ᵀ * joinCols x μ

lemma isPsd_of_isFeasibleGram {C k : ℕ} {G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ}
    (hG : IsFeasibleGram G) : IsPsd G := by
  obtain ⟨d, x, μ, rfl⟩ := hG
  exact isPsd_transpose_mul_self (joinCols x μ)

lemma isFeasibleGram_iff_isPsd {C k : ℕ} {G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ} :
    IsFeasibleGram G ↔ IsPsd G := by
  refine ⟨isPsd_of_isFeasibleGram, fun hG => ?_⟩
  let S := psdSqrt G
  let x : Matrix (Fin (C + k)) (Fin C) ℝ := fun r i => S r ⟨i.1, by omega⟩
  let μ : Matrix (Fin (C + k)) (Fin k) ℝ := fun r b => S r ⟨C + b.1, by omega⟩
  have hjoin : joinCols x μ = S := by
    ext r col
    unfold joinCols x μ
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  refine ⟨C + k, x, μ, ?_⟩
  rw [hjoin, (psdSqrt_isPsd hG).1, psdSqrt_mul_self hG]

/-- Index of parameter vector `x_i` (`i ∈ [C]`) inside `Fin (C + k)`. -/
def idxX {C k : ℕ} (i : Fin C) : Fin (C + k) := ⟨i.1, by omega⟩

/-- Index of class mean `μ_b` (`b ∈ [k]`) inside `Fin (C + k)` (explicitly column `C + b`). -/
def idxMu {C k : ℕ} (b : Fin k) : Fin (C + k) := ⟨C + b.1, by omega⟩

/-- Top-left `C × C` block `G_{[C],[C]} = xᵀ x`. -/
def topLeftBlock {C k : ℕ} (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) :
    Matrix (Fin C) (Fin C) ℝ :=
  fun i j => G (idxX i) (idxX j)

/-- Column `G_{[C], C + b} = xᵀ μ_b ∈ ℝ^C`. -/
def muColX {C k : ℕ} (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (b : Fin k) : Fin C → ℝ :=
  fun i => G (idxX i) (idxMu b)

/-- First `C` coordinates `g_{[C]}` of `g ∈ ℝ^{C + k}`. -/
def headX {C k : ℕ} (g : Fin (C + k) → ℝ) : Fin C → ℝ :=
  fun i => g (idxX i)

lemma topLeftBlock_isPsd {C k : ℕ} {G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ} (hG : IsPsd G) :
    IsPsd (topLeftBlock G) :=
  isPsd_submatrix hG idxX

/-- Softmax probability `sm_α(u) = exp(u_α) / ∑_{j=1}^C exp(u_j)`. -/
noncomputable def softmax {C : ℕ} (α : Fin C) (u : Fin C → ℝ) : ℝ :=
  rexp (u α) / ∑ j : Fin C, rexp (u j)

lemma softmax_pos {C : ℕ} (α : Fin C) (u : Fin C → ℝ) : 0 < softmax α u := by
  unfold softmax
  have hden : 0 < ∑ j : Fin C, rexp (u j) :=
    lt_of_lt_of_le (rexp_pos (u α))
      (Finset.single_le_sum (f := fun j => rexp (u j)) (fun j _ => (rexp_pos _).le) (Finset.mem_univ α))
  exact div_pos (rexp_pos _) hden

lemma softmax_le_one {C : ℕ} (α : Fin C) (u : Fin C → ℝ) : softmax α u ≤ 1 := by
  unfold softmax
  have hden : 0 < ∑ j : Fin C, rexp (u j) :=
    lt_of_lt_of_le (rexp_pos (u α))
      (Finset.single_le_sum (f := fun j => rexp (u j)) (fun j _ => (rexp_pos _).le) (Finset.mem_univ α))
  rw [div_le_one hden]
  exact Finset.single_le_sum (f := fun j => rexp (u j)) (fun j _ => (rexp_pos _).le) (Finset.mem_univ α)

lemma continuous_softmax {C : ℕ} (α : Fin C) : Continuous (softmax α) := by
  unfold softmax
  refine (continuous_rexp.comp (continuous_apply α)).div
    (continuous_finset_sum _ fun j _ => continuous_rexp.comp (continuous_apply j)) fun u => ?_
  have hden : 0 < ∑ j : Fin C, rexp (u j) :=
    lt_of_lt_of_le (rexp_pos (u α))
      (Finset.single_le_sum (f := fun j => rexp (u j)) (fun j _ => (rexp_pos _).le) (Finset.mem_univ α))
  exact hden.ne'

/-- Softmax argument `G_{[C], b} + G_{[C],[C]}^{1/2} β^{-1/2} g_{[C]}` (column `C + b`). -/
noncomputable def softmaxArg {C k : ℕ} (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (β : ℝ) (b : Fin k) (g : Fin (C + k) → ℝ) : Fin C → ℝ :=
  fun i => muColX G b i + ((psdSqrt (topLeftBlock G)) *ᵥ headX g) i / Real.sqrt β

/-- Weight functions `f_b^H(β^{-1/2} g; G)` and `f_b^I(β^{-1/2} g; G)`. -/
noncomputable def fWeight {C k : ℕ} (M : Mode) (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) (g : Fin (C + k) → ℝ) : ℝ :=
  let s := softmax α (softmaxArg G β b g)
  match M with
  | Mode.H => s * (1 - s)
  | Mode.I => ((if c b = α then (1 : ℝ) else 0) - s) ^ 2

lemma fWeight_nonneg {C k : ℕ} (M : Mode) (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) (g : Fin (C + k) → ℝ) :
    0 ≤ fWeight M c α G β b g := by
  unfold fWeight
  cases M
  · exact mul_nonneg (softmax_pos α _).le (sub_nonneg.mpr (softmax_le_one α _))
  · exact sq_nonneg _

lemma fWeight_le_one {C k : ℕ} (M : Mode) (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) (g : Fin (C + k) → ℝ) :
    fWeight M c α G β b g ≤ 1 := by
  unfold fWeight
  have hs0 : 0 ≤ softmax α (softmaxArg G β b g) := (softmax_pos α _).le
  have hs1 : softmax α (softmaxArg G β b g) ≤ 1 := softmax_le_one α _
  cases M
  · nlinarith
  · split_ifs <;> nlinarith

lemma fWeight_H_le_quarter {C k : ℕ} (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) (g : Fin (C + k) → ℝ) :
    fWeight Mode.H c α G β b g ≤ 1 / 4 := by
  unfold fWeight
  nlinarith [sq_nonneg (softmax α (softmaxArg G β b g) - 1 / 2)]

lemma continuous_fWeight {C k : ℕ} (M : Mode) (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) :
    Continuous (fWeight M c α G β b) := by
  have harg : Continuous (softmaxArg G β b) := by
    refine continuous_pi fun i => ?_
    show Continuous (fun g : Fin (C + k) → ℝ =>
      muColX G b i + (∑ j : Fin C, psdSqrt (topLeftBlock G) i j * g (idxX j)) / Real.sqrt β)
    refine continuous_const.add ?_
    refine (continuous_finset_sum _ fun j _ => ?_).div_const _
    exact continuous_const.mul (continuous_apply (idxX j))
  have hsm : Continuous (fun g => softmax α (softmaxArg G β b g)) :=
    (continuous_softmax α).comp harg
  unfold fWeight
  cases M
  · exact hsm.mul (continuous_const.sub hsm)
  · exact (continuous_const.sub hsm).pow 2

lemma polyGrowth_fWeight {C k : ℕ} (M : Mode) (c : Fin k → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β : ℝ) (b : Fin k) :
    PolyGrowth (C + k) (fWeight M c α G β b) :=
  polyGrowth_of_bounded (continuous_fWeight M c α G β b) zero_le_one fun g => by
    rw [abs_of_nonneg (fWeight_nonneg M c α G β b g)]
    exact fWeight_le_one M c α G β b g

/-- Mixture expectation `∑_{b=1}^k p_b E_{g ~ N(0, I_{C+k})}[h b g]`. -/
noncomputable def mixExpect {C k : ℕ} (p : Fin k → ℝ) (h : Fin k → (Fin (C + k) → ℝ) → ℝ) : ℝ :=
  ∑ b : Fin k, p b * gaussExpect (C + k) (h b)

/-- Effective bulk law predicate: `ν` solves the fixed-point Stieltjes equation on `ℂ⁺`:
  `1 + z S(z) = φ ∑_{b=1}^k p_b E[ (S(z) f_b^M) / (β φ + S(z) f_b^M) ]`. -/
def IsEffectiveBulkLaw {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (ν : ProbLaw) : Prop :=
  ∀ z : Cx, 0 < z.im →
    1 + z * ν.stieltjes z =
      Cx.ofReal φ * ∑ b : Fin k, Cx.ofReal (p b) *
        ⟨gaussExpect (C + k) (fun g =>
           let w := Cx.ofReal (fWeight M c α G β b g)
           ((ν.stieltjes z * w) / (Cx.ofReal (β * φ) + ν.stieltjes z * w)).re),
         gaussExpect (C + k) (fun g =>
           let w := Cx.ofReal (fWeight M c α G β b g)
           ((ν.stieltjes z * w) / (Cx.ofReal (β * φ) + ν.stieltjes z * w)).im)⟩

/-- Effective spike matrix `F^M(z, G) ∈ ℝ^{(C+k)×(C+k)}` relative to a bulk law `ν`. -/
noncomputable def FMatrixOf {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (ν : ProbLaw) (z : ℝ) : Matrix (Fin (C + k)) (Fin (C + k)) ℝ :=
  let s := ν.stieltjesReal z
  fun i j =>
    β * φ * ∑ b : Fin k, p b *
      gaussExpect (C + k) (fun g =>
        let fb := fWeight M c α G β b g
        (fb / (β * φ + s * fb)) *
          (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
          (g j / Real.sqrt β + psdSqrt G j (idxMu b)))

/-- Effective right-outlier set `O_M(β, G)` relative to a bulk law `ν`:
`{z ∈ ℝ : det(z I_q - F^M(z, G)) = 0 ∧ z > sup supp(ν)}`. -/
def effectiveRightOutliersOf {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (ν : ProbLaw) : Set ℝ :=
  {z : ℝ | Matrix.det (z • (1 : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) -
             FMatrixOf M p c α φ β G ν z) = 0 ∧
           BddAbove ν.support ∧ sSup ν.support < z}

end ProblemDefinitions

/-! ## Section 7: Effective Bulk Law, Stieltjes Inversion, and Spectral-Edge Bounds -/

section EffectiveBulkTheory

/-! ### 7.1 Stieltjes Inversion, Uniqueness, Support Exclusion, and Real-Axis Limit -/

private lemma inv_sq_sub_re_im (t x η : ℝ) :
    (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).re = ((t - x) ^ 2 - η ^ 2) / ((t - x) ^ 2 + η ^ 2) ^ 2 ∧
    (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).im = (2 * η * (t - x)) / ((t - x) ^ 2 + η ^ 2) ^ 2 := by
  have hsq : (Cx.ofReal t - Cx.mk x η) ^ 2 = ⟨(t - x) ^ 2 - η ^ 2, -(2 * η * (t - x))⟩ := by
    rw [sq]; ext <;> simp <;> ring
  have hns : ((Cx.ofReal t - Cx.mk x η) ^ 2).normSq = ((t - x) ^ 2 + η ^ 2) ^ 2 := by
    rw [hsq]; unfold Cx.normSq; ring
  constructor
  · rw [Cx.inv_re, hns, hsq]
  · rw [Cx.inv_im, hns, hsq]; simp

private lemma inv_sq_sub_abs_le {t x η : ℝ} (hη : 0 < η) (ht : 1 ≤ |t|) :
    (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs ≤ max (4 : ℝ) ((2 * |x| + 1) ^ 2 / η ^ 2) / t ^ 2 := by
  have hns : (Cx.ofReal t - Cx.mk x η).normSq = (t - x) ^ 2 + η ^ 2 := by
    unfold Cx.normSq; simp
  have habs : (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs = ((t - x) ^ 2 + η ^ 2)⁻¹ := by
    rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq, hns]
  rw [habs]
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  by_cases hbig : 2 * |x| + 1 ≤ |t|
  · have htx : |t| / 2 ≤ |t - x| := by
      have h1 : |t| - |x| ≤ |t - x| := abs_sub_abs_le_abs_sub t x
      linarith
    have hsq : t ^ 2 / 4 ≤ (t - x) ^ 2 := by
      have h1 : (|t| / 2) ^ 2 ≤ |t - x| ^ 2 := pow_le_pow_left₀ (by positivity) htx 2
      rw [sq_abs, div_pow, sq_abs] at h1; linarith
    have hden : t ^ 2 / 4 ≤ (t - x) ^ 2 + η ^ 2 := by nlinarith
    calc ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ (t ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) hden
      _ = 4 / t ^ 2 := by field_simp [ht2.ne']
      _ ≤ max (4 : ℝ) ((2 * |x| + 1) ^ 2 / η ^ 2) / t ^ 2 :=
          div_le_div_of_nonneg_right (le_max_left _ _) ht2.le
  · push_neg at hbig
    have htsq : t ^ 2 ≤ (2 * |x| + 1) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbig.le 2
    have hden : η ^ 2 ≤ (t - x) ^ 2 + η ^ 2 := by nlinarith
    calc ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ (η ^ 2)⁻¹ := inv_anti₀ (by positivity) hden
      _ = ((2 * |x| + 1) ^ 2 / η ^ 2) / (2 * |x| + 1) ^ 2 := by
          have h2x : (2 * |x| + 1) ^ 2 ≠ 0 := by positivity
          field_simp [h2x, hη.ne']
      _ ≤ ((2 * |x| + 1) ^ 2 / η ^ 2) / t ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) ht2 htsq
      _ ≤ max (4 : ℝ) ((2 * |x| + 1) ^ 2 / η ^ 2) / t ^ 2 :=
          div_le_div_of_nonneg_right (le_max_right _ _) ht2.le

lemma ProbLaw.stieltjes_integrable (F : ProbLaw) {z : Cx} (hz : 0 < z.im) :
    let M : ℝ := max (4 : ℝ) ((2 * |z.re| + 1) ^ 2 / z.im ^ 2)
    (ImpIntegrable (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.re) ∧
      ∀ R : ℝ, 1 ≤ R → |(F.stieltjes z).re - rInt (-R) R (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.re)| ≤ 2 * M / R) ∧
    (ImpIntegrable (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.im) ∧
      ∀ R : ℝ, 1 ≤ R → |(F.stieltjes z).im - rInt (-R) R (fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.im)| ≤ 2 * M / R) := by
  intro M
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hden_pos : ∀ t : ℝ, 0 < ((t - z.re) ^ 2 + z.im ^ 2) ^ 2 := fun t => by positivity
  have hcre : Continuous (fun t : ℝ => ((Cx.ofReal t - z) ^ 2)⁻¹.re) := by
    have heq : (fun t : ℝ => ((Cx.ofReal t - z) ^ 2)⁻¹.re) =
        fun t => ((t - z.re) ^ 2 - z.im ^ 2) / ((t - z.re) ^ 2 + z.im ^ 2) ^ 2 := by
      ext t; exact (inv_sq_sub_re_im t z.re z.im).1
    rw [heq]
    exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
      fun t => (hden_pos t).ne'
  have hcim : Continuous (fun t : ℝ => ((Cx.ofReal t - z) ^ 2)⁻¹.im) := by
    have heq : (fun t : ℝ => ((Cx.ofReal t - z) ^ 2)⁻¹.im) =
        fun t => (2 * z.im * (t - z.re)) / ((t - z.re) ^ 2 + z.im ^ 2) ^ 2 := by
      ext t; exact (inv_sq_sub_re_im t z.re z.im).2
    rw [heq]
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
      fun t => (hden_pos t).ne'
  have hre_res := impIntegrable_of_tail_inv_sq (f := fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.re) hM
    (fun a b hab => rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _) hcre.continuousOn)
    (fun a c b hac hcb => rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (F.mono.monotoneOn _) hcre.continuousOn)
    (fun t ht => by
      rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
      calc F.cdf t * |((Cx.ofReal t - z) ^ 2)⁻¹.re|
          ≤ 1 * (((Cx.ofReal t - z) ^ 2)⁻¹).abs :=
            mul_le_mul (F.cdf_le_one t) (Cx.abs_re_le _) (abs_nonneg _) zero_le_one
        _ = (((Cx.ofReal t - Cx.mk z.re z.im) ^ 2)⁻¹).abs := by rw [one_mul]
        _ ≤ M / t ^ 2 := inv_sq_sub_abs_le hz ht)
  have him_res := impIntegrable_of_tail_inv_sq (f := fun t => F.cdf t * ((Cx.ofReal t - z) ^ 2)⁻¹.im) hM
    (fun a b hab => rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _) hcim.continuousOn)
    (fun a c b hac hcb => rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (F.mono.monotoneOn _) hcim.continuousOn)
    (fun t ht => by
      rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
      calc F.cdf t * |((Cx.ofReal t - z) ^ 2)⁻¹.im|
          ≤ 1 * (((Cx.ofReal t - z) ^ 2)⁻¹).abs :=
            mul_le_mul (F.cdf_le_one t) (Cx.abs_im_le _) (abs_nonneg _) zero_le_one
        _ = (((Cx.ofReal t - Cx.mk z.re z.im) ^ 2)⁻¹).abs := by rw [one_mul]
        _ ≤ M / t ^ 2 := inv_sq_sub_abs_le hz ht)
  exact ⟨hre_res, him_res⟩

/-- Fubini swap on bounded rectangles for `F(t) * g(t, x)` (`F` monotone in `[0, 1]`, `g` continuous). -/
private lemma hasRInt_rInt_mono_mul_cont {F : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hFmono : Monotone F) (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t ≤ 1)
    (hg : ContinuousOn g (Set.Icc c d ×ˢ Set.Icc a b)) :
    HasRInt (fun x => rInt c d (fun t => F t * g (t, x))) a b
      (rInt c d (fun t => F t * rInt a b (fun x => g (t, x)))) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hz : (fun t => F t * rInt a a (fun x => g (t, x))) = fun _ => 0 := by
      ext t; simp [rInt_self]
    rw [hz, rInt_eq_of_hasRInt (hasRInt_const 0 c d), zero_mul]
    exact hasRInt_self _ a
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  have huc : UniformContinuousOn g (Set.Icc c d ×ˢ Set.Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  -- Uniform convergence of x-Riemann sum of g(t, x) to rInt a b (g t) over t ∈ [c, d]
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc c d,
      |riemannSum (fun x => g (t, x)) a b n - rInt a b (fun x => g (t, x))| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / (2 * (b - a))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨N, fun n hn t ht => ?_⟩
    have hp_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hpn_δ : (b - a) / ((n + 1 : ℕ) : ℝ) < δ := by
      rw [div_lt_iff₀ hp_pos]
      have h1 : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < n + 1)
      have h2 : b - a < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
      nlinarith
    have hIt : HasRInt (fun x => g (t, x)) a b (rInt a b (fun x => g (t, x))) :=
      hasRInt_rInt (rIntegrable_of_continuousOn hab
        (hg.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨ht, hx⟩))
    have hstep : ∀ q : ℕ, 0 < q →
        |riemannSum (fun x => g (t, x)) a b n -
          riemannSum (fun x => g (t, x)) a b ((n + 1) * q - 1)| ≤ ε := by
      intro q hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
      have hsub := riemannSum_mul_subdiv (fun x => g (t, x)) a b (Nat.succ_pos n) hq
      have hmn : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      rw [hmn] at hsub
      rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
      have hpt : ∀ (i : Fin (n + 1)) (j : Fin q),
          |g (t, a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n + 1 : ℕ) : ℝ)) -
           g (t, a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)))| ≤
            ε / (2 * (b - a)) := by
        intro i j
        set x₁ := a + (((i : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n + 1 : ℕ) : ℝ)
        set x₂ := a + ((((i : ℕ) * q + (j : ℕ) : ℕ) : ℝ) + 1 / 2) * (b - a) / (((n + 1 : ℕ) : ℝ) * (q : ℝ))
        have hx₁ : x₁ ∈ Set.Icc a b := by
          have := midpoint_mem_Icc hab n i
          simpa [x₁, Nat.cast_add, Nat.cast_one] using this
        have hx₂ : x₂ ∈ Set.Icc a b := by
          have hlt_pq : i.1 * q + j.1 < (n + 1) * q := by
            have hi : i.1 + 1 ≤ n + 1 := i.2
            have hj : j.1 < q := j.2
            nlinarith
          have h1 := midpoint_mem_Icc hab ((n + 1) * q - 1) ⟨i.1 * q + j.1, by omega⟩
          have hpqc : (((n + 1) * q - 1 : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) * (q : ℝ) := by
            rw [Nat.cast_sub (Nat.mul_pos (Nat.succ_pos n) hq), Nat.cast_one, Nat.cast_mul]; ring
          simpa [x₂, hpqc] using h1
        have hdist : dist (t, x₁) (t, x₂) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          have hdiff : x₁ - x₂ = (((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)) * ((b - a) / ((n + 1 : ℕ) : ℝ)) := by
            dsimp only [x₁, x₂]; push_cast
            field_simp [hp_pos.ne', hq_pos.ne']; ring
          rw [hdiff, abs_mul, abs_of_pos (div_pos hba_pos hp_pos)]
          have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
          have hj1 : ((j : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast j.isLt
          have hcoef : |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| ≤ 1 := by
            rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos, abs_le]
            constructor <;> linarith
          calc |((q : ℝ) / 2 - ((j : ℕ) : ℝ) - 1 / 2) / (q : ℝ)| * ((b - a) / ((n + 1 : ℕ) : ℝ))
              ≤ 1 * ((b - a) / ((n + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = (b - a) / ((n + 1 : ℕ) : ℝ) := one_mul _
            _ < δ := hpn_δ
        exact (hδ_prop (t, x₁) ⟨ht, hx₁⟩ (t, x₂) ⟨ht, hx₂⟩ hdist).le
      calc (b - a) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)) * |∑ i : Fin (n + 1), ∑ j : Fin q, _|
          ≤ (b - a) / (((n + 1 : ℕ) : ℝ) * (q : ℝ)) * ∑ _i : Fin (n + 1), ∑ _j : Fin q, (ε / (2 * (b - a))) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ => hpt i j))) (by positivity)
        _ = ε / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hp_pos.ne', hq_pos.ne', hba_pos.ne']
        _ ≤ ε := by linarith
    have hlim_q : Tendsto (fun q : ℕ =>
        |riemannSum (fun x => g (t, x)) a b n - riemannSum (fun x => g (t, x)) a b ((n + 1) * (q + 1) - 1)|)
        atTop (𝓝 |riemannSum (fun x => g (t, x)) a b n - rInt a b (fun x => g (t, x))|) := by
      have htq : Tendsto (fun q : ℕ => riemannSum (fun x => g (t, x)) a b ((n + 1) * (q + 1) - 1))
          atTop (𝓝 (rInt a b (fun x => g (t, x)))) :=
        hIt.comp (tendsto_atTop_atTop.mpr fun B => ⟨B, fun q hq => by
          have : (n + 1) * (q + 1) ≥ q + 1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos n); omega⟩)
      exact continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub htq)
    exact le_of_tendsto hlim_q (Eventually.of_forall fun q => hstep (q + 1) (Nat.succ_pos q))
  -- Identify riemannSum of outer integral with rInt c d of (F t * riemannSum (g t) a b n)
  have hsum_eq : ∀ n : ℕ,
      riemannSum (fun x => rInt c d (fun t => F t * g (t, x))) a b n =
        rInt c d (fun t => F t * riemannSum (fun x => g (t, x)) a b n) := by
    intro n
    unfold riemannSum
    have hint_k : ∀ k : Fin (n + 1),
        HasRInt (fun t => F t * g (t, a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1))) c d
          (rInt c d (fun t => F t * g (t, a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)))) :=
      fun k => hasRInt_rInt (rIntegrable_mono_mul_continuousOn hcd (hFmono.monotoneOn _)
        (hg.comp (continuousOn_id.prodMk continuousOn_const) fun t ht =>
          ⟨ht, midpoint_mem_Icc hab n k⟩))
    have hsum_int := hasRInt_const_mul ((b - a) / ((n : ℝ) + 1)) (hasRInt_finset_sum Finset.univ fun k _ => hint_k k)
    have hcongr : HasRInt (fun t => F t * (((b - a) / ((n : ℝ) + 1)) *
        ∑ k : Fin (n + 1), g (t, a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)))) c d
        (((b - a) / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1),
          rInt c d (fun t => F t * g (t, a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)))) :=
      hasRInt_congr hcd (fun t _ => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring) hsum_int
    exact (rInt_eq_of_hasRInt hcongr).symm
  -- Pass n → ∞ using uniform bound on [c, d]
  have htarget_int : RIntegrable (fun t => F t * rInt a b (fun x => g (t, x))) c d :=
    rIntegrable_mono_mul_continuousOn hcd (hFmono.monotoneOn _)
      (continuousOn_rInt_param hcd hab hg)
  rw [HasRInt, Metric.tendsto_atTop]
  intro ε hε
  have hdc1 : 0 < d - c + 1 := by linarith
  obtain ⟨N, hN⟩ := hunif (ε / (2 * (d - c + 1))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, hsum_eq n]
  have hcur_int : RIntegrable (fun t => F t * riemannSum (fun x => g (t, x)) a b n) c d := by
    refine rIntegrable_mono_mul_continuousOn hcd (hFmono.monotoneOn _) ?_
    unfold riemannSum
    exact continuousOn_const.mul (continuousOn_finset_sum _ fun k _ =>
      hg.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, midpoint_mem_Icc hab n k⟩)
  have hsub := hasRInt_sub (hasRInt_rInt hcur_int) (hasRInt_rInt htarget_int)
  have hbd := abs_hasRInt_le_const hcd hsub (M := ε / (2 * (d - c + 1))) fun t ht => by
    have hfac : F t * riemannSum (fun x => g (t, x)) a b n - F t * rInt a b (fun x => g (t, x)) =
        F t * (riemannSum (fun x => g (t, x)) a b n - rInt a b (fun x => g (t, x))) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (hF0 t)]
    calc F t * |riemannSum (fun x => g (t, x)) a b n - rInt a b (fun x => g (t, x))|
        ≤ 1 * (ε / (2 * (d - c + 1))) := mul_le_mul (hF1 t) (hN n hn t ht) (abs_nonneg _) zero_le_one
      _ = ε / (2 * (d - c + 1)) := one_mul _
  have hlt : ε / (2 * (d - c + 1)) * (d - c) < ε := by
    have hdc1 : 0 < d - c + 1 := by linarith
    have hrew : ε / (2 * (d - c + 1)) * (d - c) = (ε / 2) * ((d - c) / (d - c + 1)) := by
      field_simp [hdc1.ne']
    rw [hrew]
    have hfrac : (d - c) / (d - c + 1) ≤ 1 := (div_le_one hdc1).mpr (by linarith)
    nlinarith
  exact hbd.trans_lt hlt

/-- If `f_R → f` uniformly on `[a, b]` as `R → ∞` and `HasRInt f_R a b (I R)` with `I R → I`, then
`HasRInt f a b I`. -/
private lemma hasRInt_of_uniform_approx {f : ℝ → ℝ} {fR : ℝ → ℝ → ℝ} {IR : ℝ → ℝ} {a b I C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C)
    (hR_int : ∀ R : ℝ, 1 ≤ R → HasRInt (fR R) a b (IR R))
    (hunif : ∀ R : ℝ, 1 ≤ R → ∀ x ∈ Set.Icc a b, |f x - fR R x| ≤ C / R)
    (hI_lim : Tendsto IR atTop (𝓝 I)) :
    HasRInt f a b I := by
  rw [HasRInt, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hI_lim (ε / 3) (by positivity)
  set R : ℝ := max 1 (max R₁ (3 * C * (b - a + 1) / ε + 1))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_geR1 : R₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_pos : 0 < R := by linarith
  have hIR_err : |IR R - I| < ε / 3 := by simpa [Real.dist_eq] using hR₁ R hR_geR1
  have hC_err : (C / R) * (b - a) < ε / 3 := by
    have hbig : 3 * C * (b - a + 1) / ε < R := lt_of_lt_of_le (by linarith)
      ((le_max_right _ _).trans (le_max_right _ _))
    have hmul : 3 * C * (b - a + 1) < R * ε := (div_lt_iff₀ hε).mp hbig
    have hba1 : C * (b - a) ≤ C * (b - a + 1) := by nlinarith
    have hrew : (C / R) * (b - a) = (C * (b - a)) / R := by ring
    rw [hrew, div_lt_iff₀ hR_pos]; linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hR_int R hR_ge1) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have h1 : |riemannSum f a b n - riemannSum (fR R) a b n| ≤ (C / R) * (b - a) := by
    have hsub : riemannSum f a b n - riemannSum (fR R) a b n =
        ((b - a) / ((n : ℝ) + 1)) * ∑ k : Fin (n + 1),
          (f (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1)) -
           fR R (a + (((k : ℕ) : ℝ) + 1 / 2) * (b - a) / ((n : ℝ) + 1))) := by
      unfold riemannSum; rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
    calc (b - a) / ((n : ℝ) + 1) * |∑ k : Fin (n + 1), _|
        ≤ (b - a) / ((n : ℝ) + 1) * ∑ _k : Fin (n + 1), (C / R) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => hunif R hR_ge1 _ (midpoint_mem_Icc hab n k))) (by positivity)
      _ = (C / R) * (b - a) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
          have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hn_ne]
  have h2 : |riemannSum (fR R) a b n - IR R| < ε / 3 := by simpa [Real.dist_eq] using hN n hn
  have htri : |riemannSum f a b n - I| ≤
      |riemannSum f a b n - riemannSum (fR R) a b n| + |riemannSum (fR R) a b n - IR R| + |IR R - I| := by
    have hrew : riemannSum f a b n - I =
        (riemannSum f a b n - riemannSum (fR R) a b n) + (riemannSum (fR R) a b n - IR R) + (IR R - I) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Exact Poisson-convolution identity for `∫_a^b Im S_F(x + iη) dx` (for any `ProbLaw F`, `a ≤ b`, `η > 0`). -/
theorem ProbLaw.rInt_im_stieltjes_eq (F : ProbLaw) {a b η : ℝ} (hab : a ≤ b) (hη : 0 < η) :
    HasRInt (fun x => (F.stieltjes ⟨x, η⟩).im) a b
      (impInt (fun u => (F.cdf (b + η * u) - F.cdf (a + η * u)) * (1 + u ^ 2)⁻¹)) := by
  let g : ℝ × ℝ → ℝ := fun p => (2 * η * (p.1 - p.2)) / ((p.1 - p.2) ^ 2 + η ^ 2) ^ 2
  have hg_cont : Continuous g :=
    (continuous_const.mul (continuous_fst.sub continuous_snd)).div
      ((((continuous_fst.sub continuous_snd).pow 2).add continuous_const).pow 2)
      fun p => ne_of_gt (by positivity)
  have hg_eq : ∀ t x : ℝ, ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im = g (t, x) :=
    fun t x => (inv_sq_sub_re_im t x η).2
  -- FTC in x: ∫_a^b g(t, x) dx = η / ((t - b)^2 + η^2) - η / ((t - a)^2 + η^2)
  have hftc_x : ∀ t : ℝ, rInt a b (fun x => g (t, x)) =
      η / ((t - b) ^ 2 + η ^ 2) - η / ((t - a) ^ 2 + η ^ 2) := by
    intro t
    have hderiv : ∀ x ∈ Set.Ioo a b,
        HasDerivAt (fun s => η / ((t - s) ^ 2 + η ^ 2)) (g (t, x)) x := fun x _ => by
      have hden_ne : (t - x) ^ 2 + η ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hsub : HasDerivAt (fun s : ℝ => t - s) (-1) x := by
        simpa using hasDerivAt_sub_real (hasDerivAt_const x t) (hasDerivAt_id x)
      have hsq : HasDerivAt (fun s : ℝ => (t - s) ^ 2) (2 * (t - x) * (-1)) x := by
        have h2 := (hasDerivAt_pow 2 (t - x)).comp x hsub
        simpa [Function.comp_apply, pow_one] using h2
      have hden : HasDerivAt (fun s : ℝ => (t - s) ^ 2 + η ^ 2) (2 * (t - x) * (-1)) x := by
        simpa using hasDerivAt_add_real hsq (hasDerivAt_const x (η ^ 2))
      have hni := (hasDerivAt_neg_inv hden_ne).comp x hden
      have hmul := hasDerivAt_neg_real (hasDerivAt_const_mul_real η hni)
      convert hmul using 1
      · ext s; simp [Function.comp_apply, div_eq_mul_inv]
      · dsimp only [g]; field_simp [hden_ne]
    have hFc : ContinuousOn (fun s => η / ((t - s) ^ 2 + η ^ 2)) (Set.Icc a b) :=
      continuousOn_const.div (((continuousOn_const.sub continuousOn_id).pow 2).add continuousOn_const)
        fun s _ => ne_of_gt (by positivity)
    have hfc : ContinuousOn (fun x => g (t, x)) (Set.Icc a b) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact rInt_eq_of_hasRInt (hasRInt_of_hasDerivAt hab hfc hFc hderiv)
  -- Poisson kernel integrability & affine change of variables for c ∈ {a, b}
  have hpois : ∀ c : ℝ,
      HasImpInt (fun t => F.cdf t * (η / ((t - c) ^ 2 + η ^ 2)))
        (impInt (fun u => F.cdf (c + η * u) * (1 + u ^ 2)⁻¹)) := by
    intro c
    have hPc : Continuous (fun t : ℝ => η / ((t - c) ^ 2 + η ^ 2)) :=
      continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun t => ne_of_gt (by positivity)
    set M_c : ℝ := η * max (4 : ℝ) ((2 * |c| + 1) ^ 2 / η ^ 2)
    have hMc : 0 ≤ M_c := by positivity
    have htail_c : ∀ t : ℝ, 1 ≤ |t| → |F.cdf t * (η / ((t - c) ^ 2 + η ^ 2))| ≤ M_c / t ^ 2 := by
      intro t ht
      rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t), abs_of_pos (by positivity)]
      have h1 := inv_sq_sub_abs_le (x := c) hη ht
      have habs_eq : (((Cx.ofReal t - Cx.mk c η) ^ 2)⁻¹).abs = ((t - c) ^ 2 + η ^ 2)⁻¹ := by
        rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq]; unfold Cx.normSq; simp
      rw [habs_eq] at h1
      calc F.cdf t * (η / ((t - c) ^ 2 + η ^ 2))
          ≤ 1 * (η * ((t - c) ^ 2 + η ^ 2)⁻¹) := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (F.cdf_le_one t) (by positivity)
        _ = η * ((t - c) ^ 2 + η ^ 2)⁻¹ := one_mul _
        _ ≤ η * (max (4 : ℝ) ((2 * |c| + 1) ^ 2 / η ^ 2) / t ^ 2) := mul_le_mul_of_nonneg_left h1 hη.le
        _ = M_c / t ^ 2 := by dsimp only [M_c]; ring
    have hint_orig := (impIntegrable_of_tail_inv_sq hMc
      (fun u v huv => rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hPc.continuousOn)
      (fun u m v hum hmv => rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _) hPc.continuousOn)
      htail_c).1
    have hshift := impInt_add_const_of_tail c hMc
      (fun u v huv => rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hPc.continuousOn)
      (fun u m v hum hmv => rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _) hPc.continuousOn)
      htail_c
    have hscale := hasImpInt_const_mul η (hasImpInt_const_mul_arg hη.ne' hshift)
    have hval_eq : η * (|η|⁻¹ * impInt (fun t => F.cdf t * (η / ((t - c) ^ 2 + η ^ 2)))) =
        impInt (fun t => F.cdf t * (η / ((t - c) ^ 2 + η ^ 2))) := by
      rw [abs_of_pos hη]; field_simp [hη.ne']
    rw [hval_eq] at hscale
    have hfn_eq : ∀ u : ℝ, η * (F.cdf (η * u + c) * (η / ((η * u + c - c) ^ 2 + η ^ 2))) =
        F.cdf (c + η * u) * (1 + u ^ 2)⁻¹ := fun u => by
      have h1 : η * u + c = c + η * u := add_comm _ _
      have h2 : η * u + c - c = η * u := by ring
      rw [h2, h1]
      have hden1 : (η * u) ^ 2 + η ^ 2 ≠ 0 := ne_of_gt (by positivity)
      have hden2 : 1 + u ^ 2 ≠ 0 := ne_of_gt (by positivity)
      field_simp [hden1, hden2, hη.ne']; ring
    have hchange := hasImpInt_congr hfn_eq hscale
    rw [impInt_eq_of_hasImpInt hchange]
    exact hasImpInt_impInt hint_orig
  have hdiff_imp : HasImpInt (fun t => F.cdf t * rInt a b (fun x => g (t, x)))
      (impInt (fun u => (F.cdf (b + η * u) - F.cdf (a + η * u)) * (1 + u ^ 2)⁻¹)) := by
    have hsub := hasImpInt_sub (hpois b) (hpois a)
    have hcongr : HasImpInt (fun t => F.cdf t * rInt a b (fun x => g (t, x)))
        (impInt (fun u => F.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
          impInt (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹)) :=
      hasImpInt_congr (fun t => by rw [hftc_x t]; ring) hsub
    have hsub_u : ImpIntegrable (fun u => F.cdf (b + η * u) * (1 + u ^ 2)⁻¹) ∧
        ImpIntegrable (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹) := by
      have hmk : ∀ c : ℝ, ImpIntegrable (fun u => F.cdf (c + η * u) * (1 + u ^ 2)⁻¹) := fun c => by
        have hc_inv : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
          (continuous_const.add (continuous_pow 2)).inv₀ fun u => by positivity
        have hFshift : Monotone (fun u => F.cdf (c + η * u)) := fun u v huv =>
          F.mono (by nlinarith)
        exact (impIntegrable_of_tail_inv_sq zero_le_one
          (fun u v huv => rIntegrable_mono_mul_continuousOn huv (hFshift.monotoneOn _) hc_inv.continuousOn)
          (fun u m v hum hmv => rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hFshift.monotoneOn _) hc_inv.continuousOn)
          (fun u hu => by
            rw [abs_mul, abs_of_nonneg (F.cdf_nonneg _), abs_of_pos (by positivity)]
            have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
            calc F.cdf (c + η * u) * (1 + u ^ 2)⁻¹ ≤ 1 * (1 + u ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_right (F.cdf_le_one _) (by positivity)
              _ = (1 + u ^ 2)⁻¹ := one_mul _
              _ ≤ 1 / u ^ 2 := by rw [one_div]; exact inv_anti₀ hu2 (by linarith))).1
      exact ⟨hmk b, hmk a⟩
    have hrhs_eq : impInt (fun u => F.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
        impInt (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹) =
        impInt (fun u => (F.cdf (b + η * u) - F.cdf (a + η * u)) * (1 + u ^ 2)⁻¹) := by
      rw [← impInt_sub hsub_u.1 hsub_u.2]
      congr 1; ext u; ring
    rwa [hrhs_eq] at hcongr
  -- Apply uniform approximation to pass R → ∞
  set X : ℝ := max |a| |b|
  set M_unif : ℝ := max (4 : ℝ) ((2 * X + 1) ^ 2 / η ^ 2)
  refine hasRInt_of_uniform_approx (fR := fun R x => rInt (-R) R (fun t => F.cdf t * g (t, x)))
    (IR := fun R => rInt (-R) R (fun t => F.cdf t * rInt a b (fun x => g (t, x))))
    (C := 2 * M_unif) hab (by positivity) ?_ ?_ hdiff_imp.2
  · intro R hR
    exact hasRInt_rInt_mono_mul_cont hab (by linarith) F.mono F.cdf_nonneg F.cdf_le_one hg_cont.continuousOn
  · intro R hR x hx
    have hx_le : |x| ≤ X := by
      dsimp only [X]; rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
             by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
    have hM_le : max (4 : ℝ) ((2 * |x| + 1) ^ 2 / η ^ 2) ≤ M_unif := by
      dsimp only [M_unif]
      refine max_le (le_max_left _ _) ((div_le_div_of_nonneg_right ?_ (by positivity)).trans (le_max_right _ _))
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hbd_x := (F.stieltjes_integrable (z := ⟨x, η⟩) hη).2.2 R hR
    have hfn_eq : (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) = fun t => F.cdf t * g (t, x) := by
      ext t; rw [hg_eq t x]
    rw [hfn_eq] at hbd_x
    exact hbd_x.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- Uniqueness of a Borel probability law from its complex Stieltjes transform on `ℂ⁺`. -/
theorem ProbLaw.eq_of_stieltjes_eq {F₁ F₂ : ProbLaw}
    (h : ∀ z : Cx, 0 < z.im → F₁.stieltjes z = F₂.stieltjes z) : F₁ = F₂ := by
  have hint_shift : ∀ (F : ProbLaw) (c η : ℝ), 0 < η →
      ImpIntegrable (fun u => F.cdf (c + η * u) * (1 + u ^ 2)⁻¹) := fun F c η hη => by
    have hc_inv : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun u => by positivity
    have hFm : Monotone (fun u => F.cdf (c + η * u)) := fun u v huv => F.mono (by nlinarith)
    exact (impIntegrable_of_tail_inv_sq zero_le_one
      (fun u v huv => rIntegrable_mono_mul_continuousOn huv (hFm.monotoneOn _) hc_inv.continuousOn)
      (fun u m v hum hmv => rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hFm.monotoneOn _) hc_inv.continuousOn)
      (fun u hu => by
        rw [abs_mul, abs_of_nonneg (F.cdf_nonneg _), abs_of_pos (by positivity)]
        have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
        calc F.cdf (c + η * u) * (1 + u ^ 2)⁻¹ ≤ 1 * (1 + u ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (F.cdf_le_one _) (by positivity)
          _ = (1 + u ^ 2)⁻¹ := one_mul _
          _ ≤ 1 / u ^ 2 := by rw [one_div]; exact inv_anti₀ hu2 (by linarith))).1
  have hbot_zero : ∀ (F : ProbLaw) (η : ℝ), 0 < η →
      Tendsto (fun a : ℝ => impInt (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹)) atBot (𝓝 0) := by
    intro F η hη
    rw [Metric.tendsto_nhds]
    intro ε hε
    set R : ℝ := max 1 (4 / ε + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_tail : 2 / R < ε / 2 := by
      have hpos : 0 < R := by linarith
      have hbig : 4 / ε < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hmul : 4 < R * ε := (div_lt_iff₀ hε).mp hbig
      rw [div_lt_iff₀ hpos]; linarith
    have hFbot := (Metric.tendsto_nhds.mp F.tendsto_bot) (ε / (2 * cauchyConst)) (div_pos hε (mul_pos two_pos cauchyConst_pos))
    rw [Filter.eventually_atBot] at hFbot ⊢
    obtain ⟨A₀, hA₀⟩ := hFbot
    refine ⟨A₀ - η * R, fun a ha => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hc_inv : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun u => by positivity
    have hFm : Monotone (fun u => F.cdf (a + η * u)) := fun u v huv => F.mono (by nlinarith)
    have hres := impIntegrable_of_tail_inv_sq zero_le_one
      (fun u v huv => rIntegrable_mono_mul_continuousOn huv (hFm.monotoneOn _) hc_inv.continuousOn)
      (fun u m v hum hmv => rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hFm.monotoneOn _) hc_inv.continuousOn)
      (fun u hu => by
        rw [abs_mul, abs_of_nonneg (F.cdf_nonneg _), abs_of_pos (by positivity)]
        have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
        calc F.cdf (a + η * u) * (1 + u ^ 2)⁻¹ ≤ 1 * (1 + u ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (F.cdf_le_one _) (by positivity)
          _ = (1 + u ^ 2)⁻¹ := one_mul _
          _ ≤ 1 / u ^ 2 := by rw [one_div]; exact inv_anti₀ hu2 (by linarith))
    have hnn : 0 ≤ impInt (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹) := by
      have h0 : HasImpInt (fun _ : ℝ => (0 : ℝ)) 0 :=
        ⟨fun R _ => ⟨0, by simpa using hasRInt_const 0 (-R) R⟩,
         tendsto_const_nhds.congr fun R => by simp [rInt_eq_of_hasRInt (hasRInt_const 0 (-R) R)]⟩
      exact hasImpInt_mono h0 (hasImpInt_impInt hres.1) fun u => mul_nonneg (F.cdf_nonneg _) (by positivity)
    have hFaR : F.cdf (a + η * R) < ε / (2 * cauchyConst) := by
      have h1 := hA₀ (a + η * R) (by linarith)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (F.cdf_nonneg _)] at h1
    have hmid : rInt (-R) R (fun u => F.cdf (a + η * u) * (1 + u ^ 2)⁻¹) ≤
        F.cdf (a + η * R) * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) :=
      hasRInt_mono (by linarith)
        (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by linarith) (hFm.monotoneOn _) hc_inv.continuousOn))
        (hasRInt_const_mul (F.cdf (a + η * R)) (hasRInt_rInt (hasImpInt_inv_one_add_sq.1 R (by linarith))))
        fun u hu => mul_le_mul_of_nonneg_right (F.mono (by nlinarith [hu.2])) (by positivity)
    have hinv_le : rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤ cauchyConst := by
      have hmono_R : ∀ R₂ : ℝ, R ≤ R₂ →
          rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤ rInt (-R₂) R₂ (fun u => (1 + u ^ 2)⁻¹) := fun R₂ hR₂ => by
        have h1 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := -R) (b := R) (by linarith) (by linarith) hc_inv.continuousOn
        have h2 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := R) (b := R₂) (by linarith) hR₂ hc_inv.continuousOn
        have hnn1 : 0 ≤ rInt (-R₂) (-R) (fun u => (1 + u ^ 2)⁻¹) := by
          simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R₂) (-R))
            (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith) hc_inv.continuousOn)) (fun _ _ => by positivity)
        have hnn2 : 0 ≤ rInt R R₂ (fun u => (1 + u ^ 2)⁻¹) := by
          simpa using hasRInt_mono hR₂ (hasRInt_const 0 R R₂)
            (hasRInt_rInt (rIntegrable_of_continuousOn hR₂ hc_inv.continuousOn)) (fun _ _ => by positivity)
        linarith
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hasImpInt_inv_one_add_sq.2
        ((eventually_ge_atTop R).mono hmono_R)
    have htail_bd := hres.2 R hR1
    have hmid_lt : F.cdf (a + η * R) * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) < ε / 2 := by
      have h1 : F.cdf (a + η * R) * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤
          F.cdf (a + η * R) * cauchyConst := mul_le_mul_of_nonneg_left hinv_le (F.cdf_nonneg _)
      have h2 : F.cdf (a + η * R) * cauchyConst < ε / 2 := by
        have := (lt_div_iff₀ (mul_pos two_pos cauchyConst_pos)).mp hFaR
        linarith
      linarith
    rw [abs_of_nonneg hnn]
    linarith [(abs_le.mp htail_bd).2]
  -- Equal Poisson convolutions at every b and η > 0
  have hpois_eq : ∀ (b η : ℝ), 0 < η →
      impInt (fun u => F₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) =
        impInt (fun u => F₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹) := by
    intro b η hη
    have hsub_eq : ∀ a : ℝ, a ≤ b →
        impInt (fun u => F₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
          impInt (fun u => F₁.cdf (a + η * u) * (1 + u ^ 2)⁻¹) =
        impInt (fun u => F₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
          impInt (fun u => F₂.cdf (a + η * u) * (1 + u ^ 2)⁻¹) := by
      intro a hab
      have h1 := F₁.rInt_im_stieltjes_eq hab hη
      have h2 := F₂.rInt_im_stieltjes_eq hab hη
      have h2' : HasRInt (fun x => (F₁.stieltjes ⟨x, η⟩).im) a b
          (impInt (fun u => (F₂.cdf (b + η * u) - F₂.cdf (a + η * u)) * (1 + u ^ 2)⁻¹)) :=
        hasRInt_congr hab (fun x _ => congrArg Cx.im (h ⟨x, η⟩ hη).symm) h2
      have heq := hasRInt_unique h1 h2'
      have hrew1 : (fun u => (F₁.cdf (b + η * u) - F₁.cdf (a + η * u)) * (1 + u ^ 2)⁻¹) =
          fun u => F₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹ - F₁.cdf (a + η * u) * (1 + u ^ 2)⁻¹ := by ext u; ring
      have hrew2 : (fun u => (F₂.cdf (b + η * u) - F₂.cdf (a + η * u)) * (1 + u ^ 2)⁻¹) =
          fun u => F₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹ - F₂.cdf (a + η * u) * (1 + u ^ 2)⁻¹ := by ext u; ring
      rw [hrew1, hrew2, impInt_sub (hint_shift F₁ b η hη) (hint_shift F₁ a η hη),
        impInt_sub (hint_shift F₂ b η hη) (hint_shift F₂ a η hη)] at heq
      exact heq
    have hl1 : Tendsto (fun a : ℝ => impInt (fun u => F₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
        impInt (fun u => F₁.cdf (a + η * u) * (1 + u ^ 2)⁻¹)) atBot
        (𝓝 (impInt (fun u => F₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) - 0)) :=
      tendsto_const_nhds.sub (hbot_zero F₁ η hη)
    have hl2 : Tendsto (fun a : ℝ => impInt (fun u => F₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹) -
        impInt (fun u => F₂.cdf (a + η * u) * (1 + u ^ 2)⁻¹)) atBot
        (𝓝 (impInt (fun u => F₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹) - 0)) :=
      tendsto_const_nhds.sub (hbot_zero F₂ η hη)
    have hl1' := hl1.congr' ((eventually_le_atBot b).mono hsub_eq)
    have huniq := tendsto_nhds_unique hl1' hl2
    linarith
  -- Deduce F₁.cdf x ≤ F₂.cdf y for all x < y, then use right-continuity!
  have hle_of_eq : ∀ (G₁ G₂ : ProbLaw),
      (∀ b η : ℝ, 0 < η → impInt (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) =
        impInt (fun u => G₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹)) →
      ∀ x : ℝ, G₁.cdf x ≤ G₂.cdf x := by
    intro G₁ G₂ heq x
    have hxy : ∀ y : ℝ, x < y → G₁.cdf x ≤ G₂.cdf y := by
      intro y hxy_lt
      set b := (x + y) / 2
      set r := (y - x) / 2
      have hr : 0 < r := by dsimp only [r]; linarith
      have hR_ineq : ∀ R : ℝ, 1 ≤ R →
          G₁.cdf x * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤
            G₂.cdf y * cauchyConst + 2 / R := by
        intro R hR
        set η : ℝ := r / (2 * R)
        have hη : 0 < η := by positivity
        have hc_inv : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
          (continuous_const.add (continuous_pow 2)).inv₀ fun u => by positivity
        have hG1m : Monotone (fun u => G₁.cdf (b + η * u)) := fun u v huv => G₁.mono (by nlinarith)
        have hG2m : Monotone (fun u => G₂.cdf (b + η * u)) := fun u v huv => G₂.mono (by nlinarith)
        have h1_low : G₁.cdf x * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤
            rInt (-R) R (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) :=
          hasRInt_mono (by linarith)
            (hasRInt_const_mul (G₁.cdf x) (hasRInt_rInt (hasImpInt_inv_one_add_sq.1 R (by linarith))))
            (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by linarith) (hG1m.monotoneOn _) hc_inv.continuousOn))
            fun u hu => by
              have hbu : x ≤ b + η * u := by
                have h1 : -R ≤ u := hu.1
                have h2 : η * (-R) = -(r / 2) := by dsimp only [η]; field_simp [show R ≠ 0 by linarith]
                have h3 : η * (-R) ≤ η * u := mul_le_mul_of_nonneg_left h1 hη.le
                dsimp only [b, r] at h2 ⊢; linarith
              exact mul_le_mul_of_nonneg_right (G₁.mono hbu) (by positivity)
        have h1_imp : rInt (-R) R (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) ≤
            impInt (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) := by
          have hmono_R : ∀ R₂ : ℝ, R ≤ R₂ →
              rInt (-R) R (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) ≤
                rInt (-R₂) R₂ (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) := fun R₂ hR₂ => by
            have h1 := rInt_add_adjacent_of_mono_mul_continuousOn (a := -R₂) (c := -R) (b := R) (by linarith) (by linarith) (hG1m.monotoneOn _) hc_inv.continuousOn
            have h2 := rInt_add_adjacent_of_mono_mul_continuousOn (a := -R₂) (c := R) (b := R₂) (by linarith) hR₂ (hG1m.monotoneOn _) hc_inv.continuousOn
            have hnn1 : 0 ≤ rInt (-R₂) (-R) (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) := by
              simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R₂) (-R))
                (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by linarith) (hG1m.monotoneOn _) hc_inv.continuousOn))
                fun _ _ => mul_nonneg (G₁.cdf_nonneg _) (by positivity)
            have hnn2 : 0 ≤ rInt R R₂ (fun u => G₁.cdf (b + η * u) * (1 + u ^ 2)⁻¹) := by
              simpa using hasRInt_mono hR₂ (hasRInt_const 0 R R₂)
                (hasRInt_rInt (rIntegrable_mono_mul_continuousOn hR₂ (hG1m.monotoneOn _) hc_inv.continuousOn))
                fun _ _ => mul_nonneg (G₁.cdf_nonneg _) (by positivity)
            linarith
          exact le_of_tendsto_of_tendsto tendsto_const_nhds (hasImpInt_impInt (hint_shift G₁ b η hη)).2
            ((eventually_ge_atTop R).mono hmono_R)
        have h2_res := impIntegrable_of_tail_inv_sq zero_le_one
          (fun u v huv => rIntegrable_mono_mul_continuousOn huv (hG2m.monotoneOn _) hc_inv.continuousOn)
          (fun u m v hum hmv => rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hG2m.monotoneOn _) hc_inv.continuousOn)
          (fun u hu => by
            rw [abs_mul, abs_of_nonneg (G₂.cdf_nonneg _), abs_of_pos (by positivity)]
            have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
            calc G₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹ ≤ 1 * (1 + u ^ 2)⁻¹ :=
                  mul_le_mul_of_nonneg_right (G₂.cdf_le_one _) (by positivity)
              _ = (1 + u ^ 2)⁻¹ := one_mul _
              _ ≤ 1 / u ^ 2 := by rw [one_div]; exact inv_anti₀ hu2 (by linarith))
        have h2_tail := h2_res.2 R hR
        have h2_mid : rInt (-R) R (fun u => G₂.cdf (b + η * u) * (1 + u ^ 2)⁻¹) ≤
            G₂.cdf y * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) :=
          hasRInt_mono (by linarith)
            (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by linarith) (hG2m.monotoneOn _) hc_inv.continuousOn))
            (hasRInt_const_mul (G₂.cdf y) (hasRInt_rInt (hasImpInt_inv_one_add_sq.1 R (by linarith))))
            fun u hu => by
              have hbu : b + η * u ≤ y := by
                have h1 : u ≤ R := hu.2
                have h2 : η * R = r / 2 := by dsimp only [η]; field_simp [show R ≠ 0 by linarith]
                have h3 : η * u ≤ η * R := mul_le_mul_of_nonneg_left h1 hη.le
                dsimp only [b, r] at h2 ⊢; linarith
              exact mul_le_mul_of_nonneg_right (G₂.mono hbu) (by positivity)
        have hinv_le : rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤ cauchyConst := by
          have hmono_R : ∀ R₂ : ℝ, R ≤ R₂ →
              rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤ rInt (-R₂) R₂ (fun u => (1 + u ^ 2)⁻¹) := fun R₂ hR₂ => by
            have h1 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := -R) (b := R) (by linarith) (by linarith) hc_inv.continuousOn
            have h2 := rInt_add_adjacent_of_continuousOn (a := -R₂) (c := R) (b := R₂) (by linarith) hR₂ hc_inv.continuousOn
            have hnn1 : 0 ≤ rInt (-R₂) (-R) (fun u => (1 + u ^ 2)⁻¹) := by
              simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R₂) (-R))
                (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith) hc_inv.continuousOn)) (fun _ _ => by positivity)
            have hnn2 : 0 ≤ rInt R R₂ (fun u => (1 + u ^ 2)⁻¹) := by
              simpa using hasRInt_mono hR₂ (hasRInt_const 0 R R₂)
                (hasRInt_rInt (rIntegrable_of_continuousOn hR₂ hc_inv.continuousOn)) (fun _ _ => by positivity)
            linarith
          exact le_of_tendsto_of_tendsto tendsto_const_nhds hasImpInt_inv_one_add_sq.2
            ((eventually_ge_atTop R).mono hmono_R)
        have hG2_mul : G₂.cdf y * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹) ≤ G₂.cdf y * cauchyConst :=
          mul_le_mul_of_nonneg_left hinv_le (G₂.cdf_nonneg y)
        rw [heq b η hη] at h1_imp
        linarith [(abs_le.mp h2_tail).2]
      have hlhs : Tendsto (fun R : ℝ => G₁.cdf x * rInt (-R) R (fun u => (1 + u ^ 2)⁻¹)) atTop
          (𝓝 (G₁.cdf x * cauchyConst)) :=
        hasImpInt_inv_one_add_sq.2.const_mul (G₁.cdf x)
      have hrhs : Tendsto (fun R : ℝ => G₂.cdf y * cauchyConst + 2 / R) atTop
          (𝓝 (G₂.cdf y * cauchyConst + 0)) := by
        have hinv : Tendsto (fun R : ℝ => (2 : ℝ) * R⁻¹) atTop (𝓝 (2 * 0)) :=
          (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := G₂.cdf y * cauchyConst)).add hinv
      have hlim := le_of_tendsto_of_tendsto hlhs hrhs ((eventually_ge_atTop (1 : ℝ)).mono hR_ineq)
      have hcpos := cauchyConst_pos
      nlinarith
    have hseq : Tendsto (fun n : ℕ => G₂.cdf (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (G₂.cdf x)) := by
      have harg : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 1)) atTop (𝓝[Set.Ici x] x) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => by simp only [Set.mem_Ici]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
        have h1 : Tendsto (fun n : ℕ => x + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (x + 0)) :=
          (tendsto_const_nhds (x := x)).add
            ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa [one_div] using h1
      exact (G₂.right_cont x).tendsto.comp harg
    exact ge_of_tendsto hseq (Eventually.of_forall fun n => hxy _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
  rw [ProbLaw.ext_iff]
  ext x
  exact le_antisymm (hle_of_eq F₁ F₂ hpois_eq x) (hle_of_eq F₂ F₁ (fun b η hη => (hpois_eq b η hη).symm) x)

/-- Support exclusion: if `Im S_F(x + iη) ≤ C * η` on `[a, b] × (0, 1)`, then `(a, b)` is
disjoint from `F.support`. -/
theorem ProbLaw.support_disjoint_of_im_stieltjes_le (F : ProbLaw) {a b C : ℝ} (hab : a < b)
    (hC : 0 ≤ C) (hle : ∀ x ∈ Set.Icc a b, ∀ η ∈ Set.Ioo (0 : ℝ) 1, (F.stieltjes ⟨x, η⟩).im ≤ C * η) :
    ∀ z ∈ Set.Ioo a b, z ∉ F.support := by
  intro z hz
  set x := (a + z) / 2
  set y := (z + b) / 2
  set c := (a + x) / 2
  set d := (y + b) / 2
  have hac : a < c := by dsimp only [c, x]; linarith [hz.1]
  have hcx : c < x := by dsimp only [c, x]; linarith [hz.1]
  have hxy : x < y := by dsimp only [x, y]; linarith [hz.1, hz.2]
  have hyd : y < d := by dsimp only [y, d]; linarith [hz.2]
  have hdb : d < b := by dsimp only [d, y]; linarith [hz.2]
  -- Show F.cdf y - F.cdf x ≤ C * (d - c) * η for all sufficiently small η > 0
  have hη_bound : ∀ η : ℝ, 0 < η → η < min 1 (min (x - c) (d - y)) →
      F.cdf y - F.cdf x ≤ C * (d - c) * η := by
    intro η hη hη_lt
    have hη1 : η < 1 := hη_lt.trans_le (min_le_left _ _)
    have hη_xc : η < x - c := hη_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hη_dy : η < d - y := hη_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hc_inv : Continuous (fun u : ℝ => (1 + u ^ 2)⁻¹) :=
      (continuous_const.add (continuous_pow 2)).inv₀ fun u => by positivity
    have hFm_d : Monotone (fun u => F.cdf (d + η * u)) := fun u v huv => F.mono (by nlinarith)
    have hFm_c : Monotone (fun u => F.cdf (c + η * u)) := fun u v huv => F.mono (by nlinarith)
    have hdiff_int : ∀ u v : ℝ, u ≤ v →
        RIntegrable (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) u v := fun u v huv => by
      have h1 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn huv (hFm_d.monotoneOn _) hc_inv.continuousOn)
      have h2 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn huv (hFm_c.monotoneOn _) hc_inv.continuousOn)
      exact ⟨_, hasRInt_congr huv (fun t _ => by ring) (hasRInt_sub h1 h2)⟩
    have hdiff_add : ∀ u m v : ℝ, u ≤ m → m ≤ v →
        rInt u m (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) +
          rInt m v (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) =
        rInt u v (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) := by
      intro u m v hum hmv
      have hsp : ∀ p q : ℝ, p ≤ q →
          rInt p q (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) =
          rInt p q (fun t => F.cdf (d + η * t) * (1 + t ^ 2)⁻¹) -
            rInt p q (fun t => F.cdf (c + η * t) * (1 + t ^ 2)⁻¹) := fun p q hpq => by
        have h1 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hpq (hFm_d.monotoneOn _) hc_inv.continuousOn)
        have h2 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hpq (hFm_c.monotoneOn _) hc_inv.continuousOn)
        exact rInt_eq_of_hasRInt (hasRInt_congr hpq (fun t _ => by ring) (hasRInt_sub h1 h2))
      rw [hsp u m hum, hsp m v hmv, hsp u v (hum.trans hmv)]
      have hd_a := rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hFm_d.monotoneOn _) hc_inv.continuousOn
      have hc_a := rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (hFm_c.monotoneOn _) hc_inv.continuousOn
      linarith
    have hdiff_nn : ∀ t : ℝ, 0 ≤ (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹ := fun t =>
      mul_nonneg (sub_nonneg.mpr (F.mono (by linarith))) (by positivity)
    have hdiff_imp : ImpIntegrable (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) :=
      (impIntegrable_of_tail_inv_sq zero_le_one hdiff_int hdiff_add fun t ht => by
        rw [abs_of_nonneg (hdiff_nn t)]
        have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
        have hle1 : F.cdf (d + η * t) - F.cdf (c + η * t) ≤ 1 := by linarith [F.cdf_le_one (d + η * t), F.cdf_nonneg (c + η * t)]
        calc (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹
            ≤ 1 * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = (1 + t ^ 2)⁻¹ := one_mul _
          _ ≤ 1 / t ^ 2 := by rw [one_div]; exact inv_anti₀ ht2 (by linarith)).1
    -- Lower bound: rInt (-1) 1 ≤ impInt
    have hlow_imp : rInt (-1) 1 (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) ≤
        impInt (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) := by
      have hmono_R : ∀ R : ℝ, 1 ≤ R →
          rInt (-1) 1 (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) ≤
            rInt (-R) R (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) := fun R hR => by
        have h1 := hdiff_add (-R) (-1) 1 (by linarith) (by linarith)
        have h2 := hdiff_add (-R) 1 R (by linarith) hR
        have hnn1 : 0 ≤ rInt (-R) (-1) (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) := by
          simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (-R) (-1))
            (hasRInt_rInt (hdiff_int (-R) (-1) (by linarith))) fun t _ => hdiff_nn t
        have hnn2 : 0 ≤ rInt 1 R (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) := by
          simpa using hasRInt_mono hR (hasRInt_const 0 1 R)
            (hasRInt_rInt (hdiff_int 1 R hR)) fun t _ => hdiff_nn t
        linarith
      exact le_of_tendsto_of_tendsto tendsto_const_nhds (hasImpInt_impInt hdiff_imp).2
        ((eventually_ge_atTop (1 : ℝ)).mono hmono_R)
    -- On [-1, 1], (1 + t^2)⁻¹ ≥ 1/2 and F(d + ηt) - F(c + ηt) ≥ F(y) - F(x)
    have hlow_box : F.cdf y - F.cdf x ≤
        rInt (-1) 1 (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) := by
      have hconst := hasRInt_const ((F.cdf y - F.cdf x) / 2) (-1) 1
      have hval : ((F.cdf y - F.cdf x) / 2) * (1 - -1) = F.cdf y - F.cdf x := by ring
      rw [hval] at hconst
      exact hasRInt_mono (by norm_num) hconst (hasRInt_rInt (hdiff_int (-1) 1 (by norm_num))) fun t ht => by
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        have hinv : (1 / 2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
        have hFc : F.cdf (c + η * t) ≤ F.cdf x := F.mono (by nlinarith [ht.2])
        have hFd : F.cdf y ≤ F.cdf (d + η * t) := F.mono (by nlinarith [ht.1])
        have hFnn : 0 ≤ F.cdf y - F.cdf x := sub_nonneg.mpr (F.mono hxy.le)
        calc (F.cdf y - F.cdf x) / 2 = (F.cdf y - F.cdf x) * (1 / 2) := by ring
          _ ≤ (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹ :=
              mul_le_mul (by linarith) hinv (by norm_num) (by linarith)
    -- Upper bound from rInt_im_stieltjes_eq
    have hupper : impInt (fun t => (F.cdf (d + η * t) - F.cdf (c + η * t)) * (1 + t ^ 2)⁻¹) ≤
        C * (d - c) * η := by
      have hcd_le : c ≤ d := (hcx.trans (hxy.trans hyd)).le
      have hr := F.rInt_im_stieltjes_eq hcd_le hη
      have hconst := hasRInt_const (C * η) c d
      have hle_int := hasRInt_mono hcd_le hr hconst fun t ht =>
        hle t ⟨hac.le.trans ht.1, ht.2.trans hdb.le⟩ η ⟨hη, hη1⟩
      linarith
    linarith
  have hFy_le_Fx : F.cdf y ≤ F.cdf x := by
    by_contra hlt
    push_neg at hlt
    set m : ℝ := min 1 (min (x - c) (d - y))
    have hm : 0 < m := lt_min zero_lt_one (lt_min (sub_pos.mpr hcx) (sub_pos.mpr hyd))
    set η : ℝ := min (m / 2) ((F.cdf y - F.cdf x) / (2 * (C * (d - c) + 1)))
    have hη_pos : 0 < η := lt_min (by linarith) (div_pos (sub_pos.mpr hlt) (by nlinarith))
    have hη_lt : η < m := (min_le_left _ _).trans_lt (by linarith)
    have hbd := hη_bound η hη_pos hη_lt
    have hle2 : C * (d - c) * η ≤ (F.cdf y - F.cdf x) / 2 := by
      have h1 : η ≤ (F.cdf y - F.cdf x) / (2 * (C * (d - c) + 1)) := min_le_right _ _
      have h2 : (C * (d - c) + 1) * η ≤ (F.cdf y - F.cdf x) / 2 := by
        have hpos_den : 0 < 2 * (C * (d - c) + 1) := by nlinarith
        have hmul := (le_div_iff₀ hpos_den).mp h1
        linarith
      linarith
    linarith
  have hconst_xy : F.cdf x = F.cdf y := le_antisymm (F.mono hxy.le) hFy_le_Fx
  exact F.not_mem_support_of_const_Icc ⟨by dsimp only [x]; linarith [hz.1], by dsimp only [y]; linarith [hz.2]⟩ hconst_xy

/-- Boundary limit: for `x > sup supp(F)`, `F.stieltjes ⟨x, η⟩ → ⟨F.stieltjesReal x, 0⟩` as `η → 0⁺`. -/
theorem ProbLaw.tendsto_stieltjes_real (F : ProbLaw) (hbdd : BddAbove F.support)
    {x : ℝ} (hx : sSup F.support < x) :
    Tendsto (fun η : ℝ => (F.stieltjes ⟨x, η⟩).re) (𝓝[>] 0) (𝓝 (F.stieltjesReal x)) ∧
    Tendsto (fun η : ℝ => (F.stieltjes ⟨x, η⟩).im) (𝓝[>] 0) (𝓝 0) := by
  set B : ℝ := (sSup F.support + x) / 2
  have hB1 : sSup F.support < B := by dsimp only [B]; linarith
  have hB2 : B < x := by dsimp only [B]; linarith
  have hxB : 0 < x - B := sub_pos.mpr hB2
  -- Split impInt = impIntIic B + impIntIci B for both re and im kernels
  have hsplit_re_im : ∀ η : ℝ, 0 < η →
      (F.stieltjes ⟨x, η⟩).re = (B - x) / ((B - x) ^ 2 + η ^ 2) +
        impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) ∧
      (F.stieltjes ⟨x, η⟩).im = η / ((B - x) ^ 2 + η ^ 2) +
        impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) := by
    intro η hη
    have hcre : Continuous (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) := by
      have heq : (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) =
          fun t => ((t - x) ^ 2 - η ^ 2) / ((t - x) ^ 2 + η ^ 2) ^ 2 := by
        ext t; exact (inv_sq_sub_re_im t x η).1
      rw [heq]
      exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div
        ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
        fun t => ne_of_gt (by positivity)
    have hcim : Continuous (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) := by
      have heq : (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) =
          fun t => (2 * η * (t - x)) / ((t - x) ^ 2 + η ^ 2) ^ 2 := by
        ext t; exact (inv_sq_sub_re_im t x η).2
      rw [heq]
      exact (continuous_const.mul (continuous_id.sub continuous_const)).div
        ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
        fun t => ne_of_gt (by positivity)
    -- Antiderivatives on [B, R]: F.cdf t = 1 on (B, R), derivative of -(Cx.ofReal t - Cx.mk x η)⁻¹
    have hftc_right : ∀ R : ℝ, B ≤ R →
        rInt B R (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) =
          (B - x) / ((B - x) ^ 2 + η ^ 2) - (R - x) / ((R - x) ^ 2 + η ^ 2) ∧
        rInt B R (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) =
          η / ((B - x) ^ 2 + η ^ 2) - η / ((R - x) ^ 2 + η ^ 2) := by
      intro R hBR
      have hd_cx : ∀ t : ℝ, HasCxDerivAt (fun w : Cx => -(w - Cx.mk x η)⁻¹) (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹) ⟨t, 0⟩ := by
        intro t
        have hne : Cx.ofReal t - Cx.mk x η ≠ 0 := by
          intro h0; have := congrArg Cx.im h0; simp at this; linarith
        intro ε hε
        set d₀ : ℝ := (Cx.ofReal t - Cx.mk x η).abs
        have hd₀ : 0 < d₀ := Cx.abs_pos hne
        refine ⟨min (d₀ / 2) (ε * d₀ ^ 3 / 2), lt_min (by positivity) (by positivity), fun w hw => ?_⟩
        by_cases hwt : w = ⟨t, 0⟩
        · subst hwt; simp [Cx.abs, Cx.normSq]
        have hwnz : w - Cx.mk x η ≠ 0 := by
          intro h0
          have h1 : d₀ ≤ (w - Cx.mk t 0).abs := by
            have : Cx.ofReal t - Cx.mk x η = -(w - Cx.mk t 0) := by
              have hof : Cx.ofReal t = Cx.mk t 0 := rfl
              rw [hof]; linear_combination h0
            rw [show d₀ = (Cx.ofReal t - Cx.mk x η).abs from rfl, this, Cx.abs_neg]
          linarith [hw.trans_le (min_le_left _ _)]
        have hge : d₀ / 2 ≤ (w - Cx.mk x η).abs := by
          have h1 : d₀ - (w - Cx.mk x η).abs ≤ (Cx.ofReal t - w).abs := by
            have hsub := Cx.abs_sub_abs_le (Cx.ofReal t - Cx.mk x η) (w - Cx.mk x η)
            have hrew : (Cx.ofReal t - Cx.mk x η) - (w - Cx.mk x η) = Cx.ofReal t - w := by ring
            rwa [hrew] at hsub
          have hrev : (Cx.ofReal t - w).abs = (w - Cx.mk t 0).abs := by
            have hof : Cx.ofReal t = Cx.mk t 0 := rfl
            rw [hof, Cx.abs_sub_rev]
          linarith [hw.trans_le (min_le_left _ _)]
        have hdiff : -(w - Cx.mk x η)⁻¹ - -(Cx.mk t 0 - Cx.mk x η)⁻¹ -
            ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹ * (w - Cx.mk t 0) =
            -((w - Cx.mk t 0) ^ 2 / ((w - Cx.mk x η) * (Cx.ofReal t - Cx.mk x η) ^ 2)) := by
          have hof : Cx.mk t 0 = Cx.ofReal t := rfl
          rw [hof]; field_simp [hne, hwnz]; ring
        rw [hdiff, Cx.abs_neg, Cx.abs_div, sq, Cx.abs_mul, Cx.abs_mul, sq, Cx.abs_mul]
        have hden : d₀ ^ 3 / 2 ≤ (w - Cx.mk x η).abs * (d₀ * d₀) := by
          have : d₀ / 2 * (d₀ * d₀) ≤ (w - Cx.mk x η).abs * (d₀ * d₀) :=
            mul_le_mul_of_nonneg_right hge (by positivity)
          linarith
        have hlt2 : (w - Cx.mk t 0).abs < ε * d₀ ^ 3 / 2 := hw.trans_le (min_le_right _ _)
        have hw_nn : 0 ≤ (w - Cx.mk t 0).abs := Cx.abs_nonneg _
        calc (w - Cx.mk t 0).abs * (w - Cx.mk t 0).abs / ((w - Cx.mk x η).abs * (d₀ * d₀))
            ≤ (w - Cx.mk t 0).abs * (w - Cx.mk t 0).abs / (d₀ ^ 3 / 2) :=
              div_le_div_of_nonneg_left (mul_nonneg hw_nn hw_nn) (by positivity) hden
          _ ≤ (ε * d₀ ^ 3 / 2) * (w - Cx.mk t 0).abs / (d₀ ^ 3 / 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlt2.le hw_nn) (by positivity)
          _ = ε * (w - Cx.mk t 0).abs := by field_simp [show d₀ ^ 3 / 2 ≠ 0 by positivity]
      have hre_deriv : ∀ t ∈ Set.Ioo B R,
          HasDerivAt (fun s => -((s - x) / ((s - x) ^ 2 + η ^ 2))) (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) t := by
        intro t _
        have h1 := (hasCxDerivAt_to_partial_x (hd_cx t)).1
        convert h1 using 1
        ext s; simp [Cx.inv_re, Cx.normSq]
      have him_deriv : ∀ t ∈ Set.Ioo B R,
          HasDerivAt (fun s => -(η / ((s - x) ^ 2 + η ^ 2))) (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) t := by
        intro t _
        have h1 := (hasCxDerivAt_to_partial_x (hd_cx t)).2
        convert h1 using 1
        ext s; simp [Cx.inv_im, Cx.normSq]
      have hFc_re : ContinuousOn (fun s => -((s - x) / ((s - x) ^ 2 + η ^ 2))) (Set.Icc B R) :=
        ((continuousOn_id.sub continuousOn_const).div
          (((continuousOn_id.sub continuousOn_const).pow 2).add continuousOn_const)
          fun s _ => ne_of_gt (by positivity)).neg
      have hFc_im : ContinuousOn (fun s => -(η / ((s - x) ^ 2 + η ^ 2))) (Set.Icc B R) :=
        (continuousOn_const.div
          (((continuousOn_id.sub continuousOn_const).pow 2).add continuousOn_const)
          fun s _ => ne_of_gt (by positivity)).neg
      have hftc1 := hasRInt_of_hasDerivAt hBR hcre.continuousOn hFc_re hre_deriv
      have hftc2 := hasRInt_of_hasDerivAt hBR hcim.continuousOn hFc_im him_deriv
      constructor
      · have hcongr := hasRInt_congr hBR (g := fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re)
          (fun t ht => by dsimp only; rw [F.cdf_eq_one_of_gt_sSup hbdd (hB1.trans ht.1), one_mul]) hftc1
        rw [rInt_eq_of_hasRInt hcongr]; ring
      · have hcongr := hasRInt_congr hBR (g := fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im)
          (fun t ht => by dsimp only; rw [F.cdf_eq_one_of_gt_sSup hbdd (hB1.trans ht.1), one_mul]) hftc2
        rw [rInt_eq_of_hasRInt hcongr]; ring
    -- ImpIntegrableIic B for both re and im kernels
    have hiic : ImpIntegrableIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) ∧
        ImpIntegrableIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) := by
      have htail_iic : ∀ t : ℝ, t ≤ B - 1 → (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs ≤ 1 / (B - t) ^ 2 := fun t ht => by
        have habs : (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs = ((t - x) ^ 2 + η ^ 2)⁻¹ := by
          rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq]; unfold Cx.normSq; simp
        rw [habs, one_div]
        exact inv_anti₀ (by nlinarith) (by nlinarith)
      constructor
      · exact (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
          (fun u v huv _ => rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hcre.continuousOn)
          (fun u m v hum hmv _ => rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _) hcre.continuousOn)
          (fun t ht => by
            rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
            exact (mul_le_mul (F.cdf_le_one t) (Cx.abs_re_le _) (abs_nonneg _) zero_le_one).trans
              (by rw [one_mul]; exact htail_iic t ht))).1
      · exact (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
          (fun u v huv _ => rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hcim.continuousOn)
          (fun u m v hum hmv _ => rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _) hcim.continuousOn)
          (fun t ht => by
            rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
            exact (mul_le_mul (F.cdf_le_one t) (Cx.abs_im_le _) (abs_nonneg _) zero_le_one).trans
              (by rw [one_mul]; exact htail_iic t ht))).1
    -- Pass R → ∞ in rInt (-R) R = rInt (-R) B + rInt B R
    have hR_re_zero : Tendsto (fun R : ℝ => (R - x) / ((R - x) ^ 2 + η ^ 2)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun R : ℝ => (2 : ℝ) * R⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (max 2 (2 * |x| + 2))] with R hR
      have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
      have hRx : R / 2 ≤ R - x := by
        have h1 : 2 * |x| + 2 ≤ R := (le_max_right _ _).trans hR
        linarith [le_abs_self x]
      have hRx_pos : 0 < R - x := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (R - x) / ((R - x) ^ 2 + η ^ 2) ≤ (R - x) / (R - x) ^ 2 :=
            div_le_div_of_nonneg_left hRx_pos.le (by positivity) (by nlinarith)
        _ = (R - x)⁻¹ := by field_simp [hRx_pos.ne']
        _ ≤ (R / 2)⁻¹ := inv_anti₀ (by linarith) hRx
        _ = 2 * R⁻¹ := by field_simp [show R ≠ 0 by linarith]
    have hR_im_zero : Tendsto (fun R : ℝ => η / ((R - x) ^ 2 + η ^ 2)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun R : ℝ => (4 * η) * R⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4 * η)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (max 2 (2 * |x| + 2))] with R hR
      have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
      have hRx : R / 2 ≤ R - x := by
        have h1 : 2 * |x| + 2 ≤ R := (le_max_right _ _).trans hR
        linarith [le_abs_self x]
      have hR_le_sq : R / 4 ≤ (R - x) ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc η / ((R - x) ^ 2 + η ^ 2) ≤ η / (R / 4) :=
            div_le_div_of_nonneg_left hη.le (by linarith) (by nlinarith)
        _ = 4 * η * R⁻¹ := by field_simp [show R ≠ 0 by linarith]
    have harg_B : Tendsto (fun R : ℝ => R + B) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have hre_orig := (hasImpInt_impInt (F.stieltjes_integrable (z := ⟨x, η⟩) hη).1.1).2
    have him_orig := (hasImpInt_impInt (F.stieltjes_integrable (z := ⟨x, η⟩) hη).2.1).2
    have hiic_re := (hasImpIntIic_impIntIic hiic.1).2.comp harg_B
    have hiic_im := (hasImpIntIic_impIntIic hiic.2).2.comp harg_B
    constructor
    · have hsum_lim : Tendsto (fun R : ℝ => rInt (-R) R (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re))
          atTop (𝓝 (impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) +
            ((B - x) / ((B - x) ^ 2 + η ^ 2) - 0))) := by
        refine (hiic_re.add (tendsto_const_nhds.sub hR_re_zero)).congr' ?_
        filter_upwards [eventually_ge_atTop (|B| + 1)] with R hR
        have h1 : -R ≤ B := by linarith [neg_abs_le B]
        have h2 : B ≤ R := by linarith [le_abs_self B]
        have hrew : B - (R + B) = -R := by ring
        rw [Function.comp_apply, hrew, ← (hftc_right R h2).1]
        exact rInt_add_adjacent_of_mono_mul_continuousOn h1 h2 (F.mono.monotoneOn _) hcre.continuousOn
      have huniq := tendsto_nhds_unique hre_orig hsum_lim
      change impInt (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) = _
      linarith
    · have hsum_lim : Tendsto (fun R : ℝ => rInt (-R) R (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im))
          atTop (𝓝 (impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) +
            (η / ((B - x) ^ 2 + η ^ 2) - 0))) := by
        refine (hiic_im.add (tendsto_const_nhds.sub hR_im_zero)).congr' ?_
        filter_upwards [eventually_ge_atTop (|B| + 1)] with R hR
        have h1 : -R ≤ B := by linarith [neg_abs_le B]
        have h2 : B ≤ R := by linarith [le_abs_self B]
        have hrew : B - (R + B) = -R := by ring
        rw [Function.comp_apply, hrew, ← (hftc_right R h2).2]
        exact rInt_add_adjacent_of_mono_mul_continuousOn h1 h2 (F.mono.monotoneOn _) hcim.continuousOn
      have huniq := tendsto_nhds_unique him_orig hsum_lim
      change impInt (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) = _
      linarith
  -- Quantitative bounds on (-∞, B] error as η → 0⁺
  have hinv_iic_bd : ∀ η : ℝ, 0 < η →
      |impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) -
        impIntIic B (fun t => F.cdf t / (t - x) ^ 2)| ≤ 3 * η ^ 2 / (x - B) ^ 3 ∧
      |impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im)| ≤ 2 * η / (x - B) ^ 2 := by
    intro η hη
    have hcre : Continuous (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) := by
      have heq : (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) =
          fun t => ((t - x) ^ 2 - η ^ 2) / ((t - x) ^ 2 + η ^ 2) ^ 2 := by
        ext t; exact (inv_sq_sub_re_im t x η).1
      rw [heq]
      exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div
        ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
        fun t => ne_of_gt (by positivity)
    have hcim : Continuous (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) := by
      have heq : (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) =
          fun t => (2 * η * (t - x)) / ((t - x) ^ 2 + η ^ 2) ^ 2 := by
        ext t; exact (inv_sq_sub_re_im t x η).2
      rw [heq]
      exact (continuous_const.mul (continuous_id.sub continuous_const)).div
        ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
        fun t => ne_of_gt (by positivity)
    have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Iic B) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht => by
        dsimp only [id]; exact ne_of_gt (sq_pos_of_neg (by linarith [Set.mem_Iic.mp ht]))
    have hftc_inv : ∀ R : ℝ, 0 ≤ R →
        HasRInt (fun t => ((t - x) ^ 2)⁻¹) (B - R) B ((B - R - x)⁻¹ - (B - x)⁻¹) := fun R hR => by
      have hderiv : ∀ t ∈ Set.Ioo (B - R) B, HasDerivAt (fun s => -(s - x)⁻¹) ((t - x) ^ 2)⁻¹ t := fun t ht => by
        have hne : t - x ≠ 0 := by linarith [ht.2]
        have hsub : HasDerivAt (fun s : ℝ => s - x) 1 t := by
          simpa using hasDerivAt_sub_real (hasDerivAt_id t) (hasDerivAt_const t x)
        simpa [Function.comp_apply] using (hasDerivAt_neg_inv hne).comp t hsub
      have hFc : ContinuousOn (fun s => -(s - x)⁻¹) (Set.Icc (B - R) B) :=
        ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs => by dsimp only [id]; linarith [hs.2]).neg
      have h := hasRInt_of_hasDerivAt (by linarith) (hinv_c.mono fun t ht => ht.2) hFc hderiv
      convert h using 1; ring
    have htail_iic : ∀ t : ℝ, t ≤ B - 1 → (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs ≤ 1 / (B - t) ^ 2 := fun t ht => by
      have habs : (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs = ((t - x) ^ 2 + η ^ 2)⁻¹ := by
        rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq]; unfold Cx.normSq; simp
      rw [habs, one_div]; exact inv_anti₀ (by nlinarith) (by nlinarith)
    have hi1 : ImpIntegrableIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re) :=
      (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
        (fun u v huv _ => rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hcre.continuousOn)
        (fun u m v hum hmv _ => rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _) hcre.continuousOn)
        (fun t ht => by
          rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
          exact (mul_le_mul (F.cdf_le_one t) (Cx.abs_re_le _) (abs_nonneg _) zero_le_one).trans
            (by rw [one_mul]; exact htail_iic t ht))).1
    have hi2 : ImpIntegrableIic B (fun t => F.cdf t / (t - x) ^ 2) := by
      have hrew : (fun t : ℝ => F.cdf t / (t - x) ^ 2) = fun t => F.cdf t * ((t - x) ^ 2)⁻¹ := by
        ext t; rw [div_eq_mul_inv]
      rw [hrew]
      exact (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
        (fun u v huv hvB => rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) (hinv_c.mono fun t ht => ht.2.trans hvB))
        (fun u m v hum hmv hvB => rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _) (hinv_c.mono fun t ht => ht.2.trans hvB))
        (fun t ht => by
          rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t), abs_of_pos (inv_pos.mpr (sq_pos_of_neg (by linarith)))]
          calc F.cdf t * ((t - x) ^ 2)⁻¹ ≤ 1 * ((t - x) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (F.cdf_le_one t) (by positivity)
            _ = 1 / (t - x) ^ 2 := by rw [one_mul, one_div]
            _ ≤ 1 / (B - t) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith))).1
    have hi3 : ImpIntegrableIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) :=
      (hasImpIntIic_of_tail_inv_sq (B := B) (M := 1) zero_le_one
        (fun u v huv _ => rIntegrable_mono_mul_continuousOn huv (F.mono.monotoneOn _) hcim.continuousOn)
        (fun u m v hum hmv _ => rInt_add_adjacent_of_mono_mul_continuousOn hum hmv (F.mono.monotoneOn _) hcim.continuousOn)
        (fun t ht => by
          rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
          exact (mul_le_mul (F.cdf_le_one t) (Cx.abs_im_le _) (abs_nonneg _) zero_le_one).trans
            (by rw [one_mul]; exact htail_iic t ht))).1
    constructor
    · refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
        ((hasImpIntIic_impIntIic hi1).2.sub (hasImpIntIic_impIntIic hi2).2)) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hsub := hasRInt_sub (hasRInt_rInt ((hasImpIntIic_impIntIic hi1).1 R hR))
        (hasRInt_rInt ((hasImpIntIic_impIntIic hi2).1 R hR))
      have hdom := hasRInt_const_mul (3 * η ^ 2 / (x - B) ^ 2) (hftc_inv R hR)
      have hbd := abs_hasRInt_le_of_le (a := B - R) (b := B) (by linarith) hsub hdom fun t ht => by
        rw [(inv_sq_sub_re_im t x η).1]
        have htx : x - B ≤ x - t := by linarith [ht.2]
        have htx_ne : t - x ≠ 0 := by linarith [ht.2]
        have htx2_pos : 0 < (t - x) ^ 2 := sq_pos_of_neg (by linarith [ht.2])
        have hden_pos : 0 < (t - x) ^ 2 + η ^ 2 := by positivity
        have hFnn : 0 ≤ F.cdf t := F.cdf_nonneg t
        have hdiff : F.cdf t * (((t - x) ^ 2 - η ^ 2) / ((t - x) ^ 2 + η ^ 2) ^ 2) - F.cdf t / (t - x) ^ 2 =
            -(F.cdf t * (η ^ 2 * (3 * (t - x) ^ 2 + η ^ 2)) / ((t - x) ^ 2 * ((t - x) ^ 2 + η ^ 2) ^ 2)) := by
          field_simp [htx_ne, hden_pos.ne']; ring
        rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
        have h3 : 3 * (t - x) ^ 2 + η ^ 2 ≤ 3 * ((t - x) ^ 2 + η ^ 2) := by nlinarith
        have hsq_ge : (x - B) ^ 2 ≤ (t - x) ^ 2 + η ^ 2 := by
          have : (x - B) ^ 2 ≤ (x - t) ^ 2 := pow_le_pow_left₀ hxB.le htx 2
          nlinarith
        calc F.cdf t * (η ^ 2 * (3 * (t - x) ^ 2 + η ^ 2)) / ((t - x) ^ 2 * ((t - x) ^ 2 + η ^ 2) ^ 2)
            ≤ 1 * (η ^ 2 * (3 * ((t - x) ^ 2 + η ^ 2))) / ((t - x) ^ 2 * ((t - x) ^ 2 + η ^ 2) ^ 2) := by
              gcongr; exact F.cdf_le_one t
          _ = 3 * η ^ 2 / ((t - x) ^ 2 * ((t - x) ^ 2 + η ^ 2)) := by
              field_simp [htx2_pos.ne', hden_pos.ne']
          _ ≤ 3 * η ^ 2 / ((t - x) ^ 2 * (x - B) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hsq_ge htx2_pos.le)
          _ = 3 * η ^ 2 / (x - B) ^ 2 * ((t - x) ^ 2)⁻¹ := by
              field_simp [htx2_pos.ne', show (x - B) ^ 2 ≠ 0 by positivity]
      have hneg_inv : (B - R - x)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have hbx_eq : -(B - x)⁻¹ = (x - B)⁻¹ := by rw [← inv_neg]; congr 1; ring
      have hmul_le : 3 * η ^ 2 / (x - B) ^ 2 * ((B - R - x)⁻¹ - (B - x)⁻¹) ≤ 3 * η ^ 2 / (x - B) ^ 3 := by
        have h1 : (B - R - x)⁻¹ - (B - x)⁻¹ ≤ (x - B)⁻¹ := by linarith
        calc 3 * η ^ 2 / (x - B) ^ 2 * ((B - R - x)⁻¹ - (B - x)⁻¹)
            ≤ 3 * η ^ 2 / (x - B) ^ 2 * (x - B)⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 3 * η ^ 2 / (x - B) ^ 3 := by field_simp [hxB.ne']
      exact hbd.trans hmul_le
    · refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hasImpIntIic_impIntIic hi3).2) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hdom := hasRInt_const_mul (2 * η / (x - B)) (hftc_inv R hR)
      have hbd := abs_hasRInt_le_of_le (a := B - R) (b := B) (by linarith)
        (hasRInt_rInt ((hasImpIntIic_impIntIic hi3).1 R hR)) hdom fun t ht => by
        rw [(inv_sq_sub_re_im t x η).2, abs_mul, abs_of_nonneg (F.cdf_nonneg t), abs_div,
          abs_of_pos (by positivity : 0 < ((t - x) ^ 2 + η ^ 2) ^ 2)]
        have htx : x - B ≤ x - t := by linarith [ht.2]
        have htx_pos : 0 < x - t := by linarith [ht.2]
        have habs_tx : |2 * η * (t - x)| = 2 * η * (x - t) := by
          rw [show 2 * η * (t - x) = -(2 * η * (x - t)) by ring, abs_neg, abs_of_pos (by positivity)]
        rw [habs_tx]
        have hden_ge : (x - t) ^ 4 ≤ ((t - x) ^ 2 + η ^ 2) ^ 2 := by
          have : (x - t) ^ 2 ≤ (t - x) ^ 2 + η ^ 2 := by nlinarith
          have h2 := pow_le_pow_left₀ (by positivity) this 2
          linarith [show ((x - t) ^ 2) ^ 2 = (x - t) ^ 4 by ring]
        have htx2_eq : (x - t) ^ 2 = (t - x) ^ 2 := by ring
        have htx2_pos : 0 < (t - x) ^ 2 := sq_pos_of_neg (by linarith [ht.2])
        calc F.cdf t * (2 * η * (x - t) / ((t - x) ^ 2 + η ^ 2) ^ 2)
            ≤ 1 * (2 * η * (x - t) / (x - t) ^ 4) := by
              refine mul_le_mul (F.cdf_le_one t) (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
                (by positivity) zero_le_one
          _ = 2 * η / ((x - t) * (t - x) ^ 2) := by
              rw [one_mul, ← htx2_eq]; field_simp [htx_pos.ne']
          _ ≤ 2 * η / ((x - B) * (t - x) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right htx (sq_nonneg _))
          _ = 2 * η / (x - B) * ((t - x) ^ 2)⁻¹ := by
              field_simp [hxB.ne', htx2_pos.ne']
      have hneg_inv : (B - R - x)⁻¹ < 0 := inv_lt_zero.mpr (by linarith)
      have hbx_eq : -(B - x)⁻¹ = (x - B)⁻¹ := by rw [← inv_neg]; congr 1; ring
      have hmul_le : 2 * η / (x - B) * ((B - R - x)⁻¹ - (B - x)⁻¹) ≤ 2 * η / (x - B) ^ 2 := by
        have h1 : (B - R - x)⁻¹ - (B - x)⁻¹ ≤ (x - B)⁻¹ := by linarith
        calc 2 * η / (x - B) * ((B - R - x)⁻¹ - (B - x)⁻¹)
            ≤ 2 * η / (x - B) * (x - B)⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * η / (x - B) ^ 2 := by field_simp [hxB.ne']
      exact hbd.trans hmul_le
  -- Combine both pieces as η → 0⁺
  have hden0 : (B - x) ^ 2 + (0 : ℝ) ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_neg (by linarith)) (sq_nonneg 0))
  have h1_re : Tendsto (fun η : ℝ => (B - x) / ((B - x) ^ 2 + η ^ 2)) (𝓝[>] 0) (𝓝 (B - x)⁻¹) := by
    have hc : ContinuousAt (fun η : ℝ => (B - x) / ((B - x) ^ 2 + η ^ 2)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuous_pow 2).continuousAt) hden0
    have hval : (B - x) / ((B - x) ^ 2 + (0 : ℝ) ^ 2) = (B - x)⁻¹ := by
      simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero]
      field_simp [show B - x ≠ 0 by linarith]
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    exact congrArg 𝓝 hval.symm
  have h1_im : Tendsto (fun η : ℝ => η / ((B - x) ^ 2 + η ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun η : ℝ => η / ((B - x) ^ 2 + η ^ 2)) 0 :=
      continuousAt_id.div (continuousAt_const.add (continuous_pow 2).continuousAt) hden0
    convert hc.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp
  have h2_re : Tendsto (fun η : ℝ => impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.re))
      (𝓝[>] 0) (𝓝 (impIntIic B (fun t => F.cdf t / (t - x) ^ 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdom : Tendsto (fun η : ℝ => 3 * η ^ 2 / (x - B) ^ 3) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun η : ℝ => 3 * η ^ 2 / (x - B) ^ 3) 0 :=
        (continuousAt_const.mul (continuous_pow 2).continuousAt).div_const _
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
    filter_upwards [self_mem_nhdsWithin] with η hη
    simpa [Real.norm_eq_abs] using (hinv_iic_bd η hη).1
  have h2_im : Tendsto (fun η : ℝ => impIntIic B (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im))
      (𝓝[>] 0) (𝓝 0) := by
    have hdom : Tendsto (fun η : ℝ => 2 * η / (x - B) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun η : ℝ => 2 * η / (x - B) ^ 2) 0 :=
        (continuousAt_const.mul continuousAt_id).div_const _
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [self_mem_nhdsWithin] with η hη
    simpa [Real.norm_eq_abs] using (hinv_iic_bd η hη).2
  constructor
  · rw [ProbLaw.stieltjesReal]
    refine (h1_re.add h2_re).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hsplit_re_im η hη).1.symm
  · have hsum_im := (h1_im.add h2_im).congr' (by
      filter_upwards [self_mem_nhdsWithin] with η hη
      exact (hsplit_re_im η hη).2.symm)
    simpa only [add_zero] using hsum_im

/-! ### 7.2 Complex Fixed-Point Solver on `ℂ⁺`, Holomorphicity, and Tail Bounds -/

/-- Complex mixture expectation `∑_b p_b E_g[F b g]`. -/
noncomputable def cmixExpect {C k : ℕ} (p : Fin k → ℝ) (F : Fin k → (Fin (C + k) → ℝ) → Cx) : Cx :=
  ⟨mixExpect p (fun b g => (F b g).re), mixExpect p (fun b g => (F b g).im)⟩

lemma mixExpect_congr {C k : ℕ} {p : Fin k → ℝ} {f g : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (h : ∀ b x, f b x = g b x) : mixExpect p f = mixExpect p g := by
  unfold mixExpect
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [gaussExpect_congr (h b)]

lemma mixExpect_const {C k : ℕ} {p : Fin k → ℝ} (hp_sum : ∑ b : Fin k, p b = 1) (c : ℝ) :
    mixExpect (C := C) p (fun _ _ => c) = c := by
  unfold mixExpect
  simp only [gaussExpect_const, ← Finset.sum_mul, hp_sum, one_mul]

lemma mixExpect_add {C k : ℕ} {p : Fin k → ℝ} {f g : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hf : ∀ b, PolyGrowth (C + k) (f b)) (hg : ∀ b, PolyGrowth (C + k) (g b)) :
    mixExpect p (fun b x => f b x + g b x) = mixExpect p f + mixExpect p g := by
  unfold mixExpect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [gaussExpect_add (hf b) (hg b), mul_add]

lemma mixExpect_sub {C k : ℕ} {p : Fin k → ℝ} {f g : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hf : ∀ b, PolyGrowth (C + k) (f b)) (hg : ∀ b, PolyGrowth (C + k) (g b)) :
    mixExpect p (fun b x => f b x - g b x) = mixExpect p f - mixExpect p g := by
  unfold mixExpect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [gaussExpect_sub (hf b) (hg b), mul_sub]

lemma mixExpect_const_mul {C k : ℕ} {p : Fin k → ℝ} (c : ℝ) {f : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hf : ∀ b, PolyGrowth (C + k) (f b)) :
    mixExpect p (fun b x => c * f b x) = c * mixExpect p f := by
  unfold mixExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [gaussExpect_const_mul c (hf b)]; ring

lemma mixExpect_mono {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b)
    {f g : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hf : ∀ b, PolyGrowth (C + k) (f b)) (hg : ∀ b, PolyGrowth (C + k) (g b))
    (hle : ∀ b x, f b x ≤ g b x) : mixExpect p f ≤ mixExpect p g := by
  unfold mixExpect
  exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (gaussExpect_mono (hf b) (hg b) (hle b)) (hp b)

lemma mixExpect_nonneg {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b)
    {f : Fin k → (Fin (C + k) → ℝ) → ℝ} (hf : ∀ b, PolyGrowth (C + k) (f b))
    (h0 : ∀ b x, 0 ≤ f b x) : 0 ≤ mixExpect p f := by
  have h := mixExpect_mono hp (f := fun _ _ => (0 : ℝ)) (fun _ => polyGrowth_const 0) hf h0
  unfold mixExpect at h
  simpa [gaussExpect_const] using h

/-- Cauchy-Schwarz inequality for `mixExpect`. -/
lemma mixExpect_cs {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b)
    {f g : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hf : ∀ b, PolyGrowth (C + k) (f b)) (hg : ∀ b, PolyGrowth (C + k) (g b)) :
    mixExpect p (fun b x => f b x * g b x) ^ 2 ≤
      mixExpect p (fun b x => f b x ^ 2) * mixExpect p (fun b x => g b x ^ 2) := by
  set A := mixExpect p (fun b x => f b x ^ 2)
  set B := mixExpect p (fun b x => f b x * g b x)
  set D := mixExpect p (fun b x => g b x ^ 2)
  have hf2 : ∀ b, PolyGrowth (C + k) (fun x => f b x ^ 2) := fun b => by
    simpa [sq] using polyGrowth_mul (hf b) (hf b)
  have hg2 : ∀ b, PolyGrowth (C + k) (fun x => g b x ^ 2) := fun b => by
    simpa [sq] using polyGrowth_mul (hg b) (hg b)
  have hfg : ∀ b, PolyGrowth (C + k) (fun x => f b x * g b x) := fun b => polyGrowth_mul (hf b) (hg b)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + D := by
    intro t
    have hpg : ∀ b, PolyGrowth (C + k) (fun x => (t * f b x - g b x) ^ 2) := fun b => by
      have hlin := polyGrowth_sub (polyGrowth_const_mul t (hf b)) (hg b)
      simpa [sq] using polyGrowth_mul hlin hlin
    have hnn := mixExpect_nonneg hp hpg fun b x => sq_nonneg _
    have hexp : mixExpect p (fun b x => (t * f b x - g b x) ^ 2) = t ^ 2 * A - 2 * t * B + D := by
      have h1 : ∀ b x, (t * f b x - g b x) ^ 2 = (t ^ 2 * f b x ^ 2 - (2 * t) * (f b x * g b x)) + g b x ^ 2 :=
        fun b x => by ring
      rw [mixExpect_congr h1,
        mixExpect_add (fun b => polyGrowth_sub (polyGrowth_const_mul _ (hf2 b)) (polyGrowth_const_mul _ (hfg b))) hg2,
        mixExpect_sub (fun b => polyGrowth_const_mul _ (hf2 b)) (fun b => polyGrowth_const_mul _ (hfg b)),
        mixExpect_const_mul (t ^ 2) hf2, mixExpect_const_mul (2 * t) hfg]
    linarith
  have hA0 : 0 ≤ A := mixExpect_nonneg hp hf2 fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hA0 with hA_eq | hA_pos
  · by_contra hlt
    push_neg at hlt
    have hBne : B ≠ 0 := by intro hB0; rw [hB0, ← hA_eq] at hlt; norm_num at hlt
    have h := hquad ((D + 1) / (2 * B))
    rw [← hA_eq, mul_zero, zero_sub] at h
    have hsimp : 2 * ((D + 1) / (2 * B)) * B = D + 1 := by field_simp [hBne]
    linarith
  · have h := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + D = (A * D - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

lemma cmixExpect_congr {C k : ℕ} {p : Fin k → ℝ} {F G : Fin k → (Fin (C + k) → ℝ) → Cx}
    (h : ∀ b x, F b x = G b x) : cmixExpect p F = cmixExpect p G := by
  ext
  · exact mixExpect_congr fun b x => congrArg Cx.re (h b x)
  · exact mixExpect_congr fun b x => congrArg Cx.im (h b x)

lemma cmixExpect_const {C k : ℕ} {p : Fin k → ℝ} (hp_sum : ∑ b : Fin k, p b = 1) (c : Cx) :
    cmixExpect (C := C) p (fun _ _ => c) = c := by
  ext
  · exact mixExpect_const (C := C) hp_sum c.re
  · exact mixExpect_const (C := C) hp_sum c.im

lemma cmixExpect_add {C k : ℕ} {p : Fin k → ℝ} {F G : Fin k → (Fin (C + k) → ℝ) → Cx}
    (hF1 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).re))
    (hF2 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).im))
    (hG1 : ∀ b, PolyGrowth (C + k) (fun x => (G b x).re))
    (hG2 : ∀ b, PolyGrowth (C + k) (fun x => (G b x).im)) :
    cmixExpect p (fun b x => F b x + G b x) = cmixExpect p F + cmixExpect p G := by
  ext
  · exact mixExpect_add hF1 hG1
  · exact mixExpect_add hF2 hG2

lemma cmixExpect_sub {C k : ℕ} {p : Fin k → ℝ} {F G : Fin k → (Fin (C + k) → ℝ) → Cx}
    (hF1 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).re))
    (hF2 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).im))
    (hG1 : ∀ b, PolyGrowth (C + k) (fun x => (G b x).re))
    (hG2 : ∀ b, PolyGrowth (C + k) (fun x => (G b x).im)) :
    cmixExpect p (fun b x => F b x - G b x) = cmixExpect p F - cmixExpect p G := by
  ext
  · exact mixExpect_sub hF1 hG1
  · exact mixExpect_sub hF2 hG2

lemma cmixExpect_const_mul {C k : ℕ} {p : Fin k → ℝ} (c : Cx) {F : Fin k → (Fin (C + k) → ℝ) → Cx}
    (hF1 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).re))
    (hF2 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).im)) :
    cmixExpect p (fun b x => c * F b x) = c * cmixExpect p F := by
  ext
  · change mixExpect p (fun b x => c.re * (F b x).re - c.im * (F b x).im) =
      c.re * mixExpect p (fun b x => (F b x).re) - c.im * mixExpect p (fun b x => (F b x).im)
    rw [mixExpect_sub (fun b => polyGrowth_const_mul _ (hF1 b)) (fun b => polyGrowth_const_mul _ (hF2 b)),
      mixExpect_const_mul c.re hF1, mixExpect_const_mul c.im hF2]
  · change mixExpect p (fun b x => c.re * (F b x).im + c.im * (F b x).re) =
      c.re * mixExpect p (fun b x => (F b x).im) + c.im * mixExpect p (fun b x => (F b x).re)
    rw [mixExpect_add (fun b => polyGrowth_const_mul _ (hF2 b)) (fun b => polyGrowth_const_mul _ (hF1 b)),
      mixExpect_const_mul c.re hF2, mixExpect_const_mul c.im hF1]

/-- Triangle inequality `|E[F]| ≤ E[|F|]` for bounded continuous `Cx`-valued functions. -/
lemma abs_cmixExpect_le {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b)
    {F : Fin k → (Fin (C + k) → ℝ) → Cx}
    (hF1 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).re))
    (hF2 : ∀ b, PolyGrowth (C + k) (fun x => (F b x).im))
    (hFa : ∀ b, PolyGrowth (C + k) (fun x => (F b x).abs)) :
    (cmixExpect p F).abs ≤ mixExpect p (fun b x => (F b x).abs) := by
  set c := cmixExpect p F
  by_cases hc : c = 0
  · rw [hc, show (0 : Cx).abs = 0 by simp [Cx.abs, Cx.normSq]]
    exact mixExpect_nonneg hp hFa fun _ _ => Cx.abs_nonneg _
  · set u : Cx := c.conj / Cx.ofReal c.abs
    have hu_abs : u.abs = 1 := by
      dsimp only [u]
      rw [Cx.abs_div, Cx.abs_conj, Cx.abs_ofReal, abs_of_pos (Cx.abs_pos hc), div_self (Cx.abs_pos hc).ne']
    have huc_re : (u * c).re = c.abs := by
      have huc : u * c = Cx.ofReal c.abs := by
        dsimp only [u]
        have hcc : c.conj * c = Cx.ofReal c.normSq := by ext <;> simp [Cx.normSq] <;> ring
        have hof_ne : Cx.ofReal c.abs ≠ 0 := by
          intro h0; exact (Cx.abs_pos hc).ne' (congrArg Cx.re h0)
        rw [div_mul_eq_mul_div, hcc, div_eq_iff hof_ne, ← Cx.ofReal_mul, ← sq, Cx.abs_sq]
      rw [huc, Cx.ofReal_re]
    rw [← huc_re, ← cmixExpect_const_mul u hF1 hF2]
    change mixExpect p (fun b x => (u * F b x).re) ≤ mixExpect p (fun b x => (F b x).abs)
    refine mixExpect_mono hp (fun b => ?_) hFa fun b x => ?_
    · change PolyGrowth (C + k) (fun x => u.re * (F b x).re - u.im * (F b x).im)
      exact polyGrowth_sub (polyGrowth_const_mul _ (hF1 b)) (polyGrowth_const_mul _ (hF2 b))
    · calc (u * F b x).re ≤ |(u * F b x).re| := le_abs_self _
        _ ≤ (u * F b x).abs := Cx.abs_re_le _
        _ = u.abs * (F b x).abs := Cx.abs_mul _ _
        _ = (F b x).abs := by rw [hu_abs, one_mul]

/-- Reusable algebraic helpers for `w - a τ` on `ℂ⁺`. -/
private lemma cx_sub_ofReal_mul_im (w a : ℝ) (τ : Cx) :
    (Cx.ofReal w - Cx.ofReal a * τ).im = -(a * τ.im) := by
  simp [Cx.sub_im, Cx.ofReal_im, Cx.mul_im, Cx.ofReal_re]

private lemma cx_sub_ofReal_mul_ne_zero {w a : ℝ} {τ : Cx} (ha : 0 < a) (hτ : 0 < τ.im) :
    Cx.ofReal w - Cx.ofReal a * τ ≠ 0 := by
  intro h0
  have h := congrArg Cx.im h0
  rw [cx_sub_ofReal_mul_im, Cx.zero_im] at h
  nlinarith

private lemma cx_sub_ofReal_mul_normSq_ge {w a : ℝ} {τ : Cx} :
    (a * τ.im) ^ 2 ≤ (Cx.ofReal w - Cx.ofReal a * τ).normSq := by
  unfold Cx.normSq
  simp only [Cx.sub_re, Cx.sub_im, Cx.ofReal_re, Cx.ofReal_im, Cx.mul_re, Cx.mul_im,
    zero_mul, sub_zero, zero_sub, add_zero, neg_sq]
  nlinarith [sq_nonneg (w - a * τ.re)]

private lemma cx_sub_ofReal_mul_abs_ge {w a : ℝ} {τ : Cx} (ha : 0 < a) (hτ : 0 < τ.im) :
    a * τ.im ≤ (Cx.ofReal w - Cx.ofReal a * τ).abs := by
  rw [Cx.abs, Real.le_sqrt (by positivity) (Cx.normSq_nonneg _)]
  exact cx_sub_ofReal_mul_normSq_ge

private lemma cx_add_mul_ofReal_ne_zero {a w : ℝ} {s : Cx} (ha : 0 < a) (hs : 0 < s.im) :
    Cx.ofReal a + s * Cx.ofReal w ≠ 0 := by
  intro h0
  have h2 := congrArg Cx.im h0
  simp only [Cx.add_im, Cx.ofReal_im, Cx.mul_im, Cx.ofReal_re, mul_zero, zero_add, Cx.zero_im] at h2
  have hw0 : w = 0 := (mul_eq_zero.mp h2).resolve_left hs.ne'
  rw [hw0, Cx.ofReal_zero, mul_zero, add_zero] at h0
  exact ha.ne' (congrArg Cx.re h0)

private lemma cx_bulk_ratio_eq {a w : ℝ} {τ : Cx} (ha : 0 < a) (hτ : 0 < τ.im) :
    ((-τ⁻¹) * Cx.ofReal w) / (Cx.ofReal a + (-τ⁻¹) * Cx.ofReal w) =
      Cx.ofReal w / (Cx.ofReal w - Cx.ofReal a * τ) := by
  have hτ_ne : τ ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hτ; linarith
  have hs_im : 0 < (-τ⁻¹).im := by
    rw [Cx.neg_im, Cx.inv_im, neg_div, neg_neg]; exact div_pos hτ (Cx.normSq_pos hτ_ne)
  have hden1 : Cx.ofReal a + (-τ⁻¹) * Cx.ofReal w ≠ 0 := cx_add_mul_ofReal_ne_zero ha hs_im
  have hden2 : Cx.ofReal w - Cx.ofReal a * τ ≠ 0 := cx_sub_ofReal_mul_ne_zero ha hτ
  rw [div_eq_div_iff hden1 hden2]
  apply mul_left_cancel₀ hτ_ne
  have hcancel : τ * (-τ⁻¹) = -1 := by rw [mul_neg, mul_inv_cancel₀ hτ_ne]
  calc τ * (-τ⁻¹ * Cx.ofReal w * (Cx.ofReal w - Cx.ofReal a * τ))
      = (τ * (-τ⁻¹)) * (Cx.ofReal w * (Cx.ofReal w - Cx.ofReal a * τ)) := by ring
    _ = -1 * (Cx.ofReal w * (Cx.ofReal w - Cx.ofReal a * τ)) := by rw [hcancel]
    _ = Cx.ofReal w * (τ * Cx.ofReal a + (τ * (-τ⁻¹)) * Cx.ofReal w) := by rw [hcancel]; ring
    _ = τ * (Cx.ofReal w * (Cx.ofReal a + -τ⁻¹ * Cx.ofReal w)) := by ring

/-- The complex fixed-point operator `Φ_z(τ) = z - β⁻¹ E[W] + β⁻¹ E[W² / (W - β φ τ)]` on `ℂ⁺`. -/
noncomputable def bulkPhi {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β : ℝ) (z τ : Cx) : Cx :=
  z - Cx.ofReal (β⁻¹ * mixExpect p W) +
    Cx.ofReal β⁻¹ * cmixExpect p (fun b g => Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))

private lemma polyGrowth_bulkKernel {C k : ℕ} {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {a : ℝ} (ha : 0 < a) {τ : Cx} (hτ : 0 < τ.im) (b : Fin k) :
    let K : (Fin (C + k) → ℝ) → Cx := fun g => Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)
    PolyGrowth (C + k) (fun g => (K g).re) ∧
    PolyGrowth (C + k) (fun g => (K g).im) ∧
    PolyGrowth (C + k) (fun g => (K g).abs) ∧
    PolyGrowth (C + k) (fun g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) := by
  intro K
  have hden_cont : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) := by
    have heq : (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) =
        fun g => (W b g - a * τ.re) ^ 2 + (a * τ.im) ^ 2 := by
      ext g; unfold Cx.normSq; simp
    rw [heq]; exact (((hW_cont b).sub continuous_const).pow 2).add continuous_const
  have hden_ne : ∀ g, (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq ≠ 0 := fun g =>
    (Cx.normSq_pos (cx_sub_ofReal_mul_ne_zero ha hτ)).ne'
  have hK_re : (fun g => (K g).re) = fun g => W b g ^ 2 * (W b g - a * τ.re) / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq := by
    ext g; dsimp only [K]; rw [Cx.div_re]; simp
  have hK_im : (fun g => (K g).im) = fun g => W b g ^ 2 * (a * τ.im) / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq := by
    ext g; dsimp only [K]; rw [Cx.div_im]; simp
  have hK_abs_le : ∀ g, (K g).abs ≤ (a * τ.im)⁻¹ := fun g => by
    dsimp only [K]; rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), ← one_div]
    exact div_le_div₀ zero_le_one (by nlinarith [hW0 b g, hW1 b g]) (by positivity)
      (cx_sub_ofReal_mul_abs_ge ha hτ)
  have hcont_re : Continuous (fun g => (K g).re) := by
    rw [hK_re]; exact (((hW_cont b).pow 2).mul ((hW_cont b).sub continuous_const)).div hden_cont hden_ne
  have hcont_im : Continuous (fun g => (K g).im) := by
    rw [hK_im]; exact (((hW_cont b).pow 2).mul continuous_const).div hden_cont hden_ne
  have hcont_abs : Continuous (fun g => (K g).abs) := by
    unfold Cx.abs Cx.normSq; exact Real.continuous_sqrt.comp ((hcont_re.pow 2).add (hcont_im.pow 2))
  refine ⟨polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcont_re (by positivity) fun g => (Cx.abs_re_le _).trans (hK_abs_le g),
    polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcont_im (by positivity) fun g => (Cx.abs_im_le _).trans (hK_abs_le g),
    polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcont_abs (by positivity) fun g => by rw [abs_of_nonneg (Cx.abs_nonneg _)]; exact hK_abs_le g,
    polyGrowth_of_bounded (M := 1 / (a * τ.im) ^ 2) (((hW_cont b).pow 2).div hden_cont hden_ne) (by positivity) fun g => ?_⟩
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Cx.normSq_nonneg _))]
  exact div_le_div₀ zero_le_one (by nlinarith [hW0 b g, hW1 b g]) (by positivity) cx_sub_ofReal_mul_normSq_ge

private lemma polyGrowth_bulkPairKernel {C k : ℕ} {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {a : ℝ} (ha : 0 < a) {τ₁ τ₂ : Cx} (hτ₁ : 0 < τ₁.im) (hτ₂ : 0 < τ₂.im) (b : Fin k) :
    let F : (Fin (C + k) → ℝ) → Cx := fun g =>
      Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) * (Cx.ofReal (W b g) - Cx.ofReal a * τ₂))
    PolyGrowth (C + k) (fun g => (F g).re) ∧
    PolyGrowth (C + k) (fun g => (F g).im) ∧
    PolyGrowth (C + k) (fun g => (F g).abs) ∧
    PolyGrowth (C + k) (fun g => W b g / (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).abs) := by
  intro F
  have hden_ne : ∀ g, ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) * (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).normSq ≠ 0 :=
    fun g => (Cx.normSq_pos (mul_ne_zero (cx_sub_ofReal_mul_ne_zero ha hτ₁) (cx_sub_ofReal_mul_ne_zero ha hτ₂))).ne'
  have hd1_re : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).re) := by simpa using (hW_cont b).sub continuous_const
  have hd1_im : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).im) := by simpa using continuous_const
  have hd2_re : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₂).re) := by simpa using (hW_cont b).sub continuous_const
  have hd2_im : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₂).im) := by simpa using continuous_const
  have hprod_re : Continuous (fun g => ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) *
      (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).re) := (hd1_re.mul hd2_re).sub (hd1_im.mul hd2_im)
  have hprod_im : Continuous (fun g => ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) *
      (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).im) := (hd1_re.mul hd2_im).add (hd1_im.mul hd2_re)
  have hprod_ns : Continuous (fun g => ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) *
      (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).normSq) := (hprod_re.pow 2).add (hprod_im.pow 2)
  have hbd : ∀ g, (F g).abs ≤ (a * τ₁.im * (a * τ₂.im))⁻¹ := fun g => by
    dsimp only [F]
    rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), Cx.abs_mul, ← one_div]
    exact div_le_div₀ zero_le_one (by nlinarith [hW0 b g, hW1 b g]) (by positivity)
      (mul_le_mul (cx_sub_ofReal_mul_abs_ge ha hτ₁) (cx_sub_ofReal_mul_abs_ge ha hτ₂) (by positivity) (Cx.abs_nonneg _))
  have hcre : Continuous (fun g => (F g).re) := by
    have heq : (fun g => (F g).re) = fun g => (W b g ^ 2 * ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) *
        (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).re) /
        ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) * (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).normSq := by
      ext g; dsimp only [F]; rw [Cx.div_re]; simp
    rw [heq]; exact (((hW_cont b).pow 2).mul hprod_re).div hprod_ns hden_ne
  have hcim : Continuous (fun g => (F g).im) := by
    have heq : (fun g => (F g).im) = fun g => (-(W b g ^ 2 * ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) *
        (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).im)) /
        ((Cx.ofReal (W b g) - Cx.ofReal a * τ₁) * (Cx.ofReal (W b g) - Cx.ofReal a * τ₂)).normSq := by
      ext g; dsimp only [F]; rw [Cx.div_im]; simp
    rw [heq]; exact (((hW_cont b).pow 2).mul hprod_im).neg.div hprod_ns hden_ne
  have hcabs : Continuous (fun g => (F g).abs) := by
    unfold Cx.abs Cx.normSq; exact Real.continuous_sqrt.comp ((hcre.pow 2).add (hcim.pow 2))
  have hA_cont : Continuous (fun g => W b g / (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).abs) := by
    have habs_c : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).abs) := by
      have heq : (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ₁).abs) =
          fun g => Real.sqrt ((W b g - a * τ₁.re) ^ 2 + (a * τ₁.im) ^ 2) := by ext g; unfold Cx.abs Cx.normSq; simp
      rw [heq]; exact Real.continuous_sqrt.comp ((((hW_cont b).sub continuous_const).pow 2).add continuous_const)
    exact (hW_cont b).div habs_c fun g => (Cx.abs_pos (cx_sub_ofReal_mul_ne_zero ha hτ₁)).ne'
  refine ⟨polyGrowth_of_bounded (M := (a * τ₁.im * (a * τ₂.im))⁻¹) hcre (by positivity) fun g => (Cx.abs_re_le _).trans (hbd g),
    polyGrowth_of_bounded (M := (a * τ₁.im * (a * τ₂.im))⁻¹) hcim (by positivity) fun g => (Cx.abs_im_le _).trans (hbd g),
    polyGrowth_of_bounded (M := (a * τ₁.im * (a * τ₂.im))⁻¹) hcabs (by positivity) fun g => by rw [abs_of_nonneg (Cx.abs_nonneg _)]; exact hbd g,
    polyGrowth_of_bounded (M := (a * τ₁.im)⁻¹) hA_cont (by positivity) fun g => ?_⟩
  rw [abs_of_nonneg (div_nonneg (hW0 b g) (Cx.abs_nonneg _)), ← one_div]
  exact div_le_div₀ zero_le_one (hW1 b g) (by positivity) (cx_sub_ofReal_mul_abs_ge ha hτ₁)

private lemma bulkPhi_im_eq {C k : ℕ} (p : Fin k → ℝ) {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (z τ : Cx) (hτ : 0 < τ.im) :
    (bulkPhi p W φ β z τ).im =
      z.im + τ.im * φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) := by
  unfold bulkPhi cmixExpect
  simp only [Cx.add_im, Cx.sub_im, Cx.ofReal_im, sub_zero, Cx.mul_im, Cx.ofReal_re, zero_mul, add_zero]
  have him_fn : ∀ b g, (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).im =
      (β * φ * τ.im) * (W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) := fun b g => by
    rw [Cx.div_im]; simp; ring
  have hpg := fun b => (polyGrowth_bulkKernel hW_cont hW0 hW1 (mul_pos hβ hφ) hτ b).2.2.2
  rw [mixExpect_congr him_fn, mixExpect_const_mul (β * φ * τ.im) hpg]
  have hcancel : β⁻¹ * (β * φ * τ.im) = τ.im * φ := by field_simp [hβ.ne']
  rw [← mul_assoc, hcancel]

private lemma bulkPhi_im_bounds {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z τ : Cx} (hτ : 0 < τ.im) :
    z.im ≤ (bulkPhi p W φ β z τ).im ∧
    (bulkPhi p W φ β z τ).im ≤ z.im + (β ^ 2 * φ * τ.im)⁻¹ := by
  rw [bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z τ hτ]
  have ha : 0 < β * φ := mul_pos hβ hφ
  have hpg := fun b => (polyGrowth_bulkKernel hW_cont hW0 hW1 ha hτ b).2.2.2
  have hnn : 0 ≤ mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) :=
    mixExpect_nonneg hp hpg fun b g => div_nonneg (sq_nonneg _) (Cx.normSq_nonneg _)
  have hle : mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) ≤
      ((β * φ * τ.im) ^ 2)⁻¹ := by
    have h1 := mixExpect_mono hp hpg (fun _ => polyGrowth_const (((β * φ * τ.im) ^ 2)⁻¹)) fun b g => by
      rw [← one_div]
      exact div_le_div₀ zero_le_one (by nlinarith [hW0 b g, hW1 b g]) (by positivity) cx_sub_ofReal_mul_normSq_ge
    rwa [mixExpect_const (C := C) hp_sum] at h1
  constructor
  · have : 0 ≤ τ.im * φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) :=
      mul_nonneg (mul_nonneg hτ.le hφ.le) hnn
    linarith
  · have hmul : τ.im * φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) ≤
        τ.im * φ * ((β * φ * τ.im) ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hle (by positivity)
    have hsimp : τ.im * φ * ((β * φ * τ.im) ^ 2)⁻¹ = (β ^ 2 * φ * τ.im)⁻¹ := by
      field_simp [hβ.ne', hφ.ne', hτ.ne']
    linarith

private lemma bulkPhi_sub_eq {C k : ℕ} (p : Fin k → ℝ) {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (z τ₁ τ₂ : Cx) (hτ₁ : 0 < τ₁.im) (hτ₂ : 0 < τ₂.im) :
    bulkPhi p W φ β z τ₁ - bulkPhi p W φ β z τ₂ =
      (τ₁ - τ₂) * Cx.ofReal φ * cmixExpect p (fun b g =>
        Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) *
          (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂))) := by
  have ha : 0 < β * φ := mul_pos hβ hφ
  have hpg1 := polyGrowth_bulkKernel hW_cont hW0 hW1 ha hτ₁
  have hpg2 := polyGrowth_bulkKernel hW_cont hW0 hW1 ha hτ₂
  have hsub : bulkPhi p W φ β z τ₁ - bulkPhi p W φ β z τ₂ =
      Cx.ofReal β⁻¹ * (cmixExpect p (fun b g => Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁)) -
        cmixExpect p (fun b g => Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂))) := by
    unfold bulkPhi; ring
  rw [hsub, ← cmixExpect_sub (fun b => (hpg1 b).1) (fun b => (hpg1 b).2.1)
    (fun b => (hpg2 b).1) (fun b => (hpg2 b).2.1)]
  have hdiff_pt : ∀ b g,
      Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) -
        Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂) =
      (Cx.ofReal (β * φ) * (τ₁ - τ₂)) *
        (Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) *
          (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂))) := fun b g => by
    have hne1 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha hτ₁
    have hne2 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha hτ₂
    field_simp [hne1, hne2]; ring
  rw [cmixExpect_congr hdiff_pt]
  have hpg_prod := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha hτ₁ hτ₂
  rw [cmixExpect_const_mul _ (fun b => (hpg_prod b).1) (fun b => (hpg_prod b).2.1)]
  rw [← mul_assoc, ← mul_assoc, ← Cx.ofReal_mul]
  have hcancel : β⁻¹ * (β * φ) = φ := by field_simp [hβ.ne']
  rw [hcancel, mul_comm (Cx.ofReal φ) (τ₁ - τ₂)]

/-- Hyperbolic contraction bound for `bulkPhi p W φ β z` on `{τ : τ.im ≥ z.im}` (for `z.im > 0`). -/
private lemma bulkPhi_hyperbolic_contraction {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z τ₁ τ₂ : Cx} (hz : 0 < z.im) (hτ₁ : z.im ≤ τ₁.im) (hτ₂ : z.im ≤ τ₂.im) :
    let q : ℝ := (β ^ 2 * φ * z.im ^ 2 + 1)⁻¹
    (bulkPhi p W φ β z τ₁ - bulkPhi p W φ β z τ₂).abs /
        Real.sqrt ((bulkPhi p W φ β z τ₁).im * (bulkPhi p W φ β z τ₂).im) ≤
      q * ((τ₁ - τ₂).abs / Real.sqrt (τ₁.im * τ₂.im)) := by
  intro q
  have hτ₁_pos : 0 < τ₁.im := lt_of_lt_of_le hz hτ₁
  have hτ₂_pos : 0 < τ₂.im := lt_of_lt_of_le hz hτ₂
  have ha : 0 < β * φ := mul_pos hβ hφ
  rw [bulkPhi_sub_eq p hW_cont hW0 hW1 hφ hβ z τ₁ τ₂ hτ₁_pos hτ₂_pos]
  rw [Cx.abs_mul, Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ]
  let F : Fin k → (Fin (C + k) → ℝ) → Cx := fun b g =>
    Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) *
      (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂))
  let A : Fin k → (Fin (C + k) → ℝ) → ℝ := fun b g => W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).abs
  let B : Fin k → (Fin (C + k) → ℝ) → ℝ := fun b g => W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).abs
  have hpg12 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha hτ₁_pos hτ₂_pos
  have hpg21 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha hτ₂_pos hτ₁_pos
  have hF_abs_eq : ∀ b g, (F b g).abs = A b g * B b g := fun b g => by
    dsimp only [F, A, B]; rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), Cx.abs_mul, sq, div_mul_div_comm]
  have hcm_le : (cmixExpect p F).abs ≤ Real.sqrt (mixExpect p (fun b g => A b g ^ 2) * mixExpect p (fun b g => B b g ^ 2)) := by
    have h1 := abs_cmixExpect_le hp (fun b => (hpg12 b).1) (fun b => (hpg12 b).2.1) (fun b => (hpg12 b).2.2.1)
    rw [mixExpect_congr hF_abs_eq] at h1
    exact h1.trans (Real.le_sqrt_of_sq_le (mixExpect_cs hp (fun b => (hpg12 b).2.2.2) (fun b => (hpg21 b).2.2.2)))
  set K₁ : ℝ := τ₁.im * φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).normSq)
  set K₂ : ℝ := τ₂.im * φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).normSq)
  have hA2_eq : mixExpect p (fun b g => A b g ^ 2) =
      mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).normSq) :=
    mixExpect_congr fun b g => by dsimp only [A]; rw [div_pow, Cx.abs_sq]
  have hB2_eq : mixExpect p (fun b g => B b g ^ 2) =
      mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).normSq) :=
    mixExpect_congr fun b g => by dsimp only [B]; rw [div_pow, Cx.abs_sq]
  have him1 : (bulkPhi p W φ β z τ₁).im = z.im + K₁ := bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z τ₁ hτ₁_pos
  have him2 : (bulkPhi p W φ β z τ₂).im = z.im + K₂ := bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z τ₂ hτ₂_pos
  have hK1_bd : 0 ≤ K₁ ∧ K₁ ≤ (β ^ 2 * φ * z.im)⁻¹ := by
    have hb := bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z) hτ₁_pos
    rw [him1] at hb
    exact ⟨by linarith, (by linarith : K₁ ≤ (β ^ 2 * φ * τ₁.im)⁻¹).trans
      (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hτ₁ (by positivity)))⟩
  have hK2_bd : 0 ≤ K₂ ∧ K₂ ≤ (β ^ 2 * φ * z.im)⁻¹ := by
    have hb := bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z) hτ₂_pos
    rw [him2] at hb
    exact ⟨by linarith, (by linarith : K₂ ≤ (β ^ 2 * φ * τ₂.im)⁻¹).trans
      (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hτ₂ (by positivity)))⟩
  have hratio : ∀ K : ℝ, 0 ≤ K → K ≤ (β ^ 2 * φ * z.im)⁻¹ → K / (z.im + K) ≤ q := fun K hK0 hK_le => by
    rw [div_le_iff₀ (by linarith)]
    dsimp only [q]
    have hden_pos : 0 < β ^ 2 * φ * z.im ^ 2 + 1 := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hden_pos]
    have hmul : K * (β ^ 2 * φ * z.im) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ β ^ 2 * φ * z.im)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    have hmul_z : K * (β ^ 2 * φ * z.im ^ 2) ≤ z.im := by
      have := mul_le_mul_of_nonneg_right hmul hz.le
      linarith [show K * (β ^ 2 * φ * z.im) * z.im = K * (β ^ 2 * φ * z.im ^ 2) by ring]
    linarith
  have hK1_q : K₁ / (z.im + K₁) ≤ q := hratio K₁ hK1_bd.1 hK1_bd.2
  have hK2_q : K₂ / (z.im + K₂) ≤ q := hratio K₂ hK2_bd.1 hK2_bd.2
  have hsq_id : φ * Real.sqrt (mixExpect p (fun b g => A b g ^ 2) * mixExpect p (fun b g => B b g ^ 2)) /
      Real.sqrt ((z.im + K₁) * (z.im + K₂)) =
      Real.sqrt ((K₁ / (z.im + K₁)) * (K₂ / (z.im + K₂))) / Real.sqrt (τ₁.im * τ₂.im) := by
    rw [hA2_eq, hB2_eq]
    have hE1_nn : 0 ≤ mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).normSq) :=
      nonneg_of_mul_nonneg_right hK1_bd.1 (by positivity)
    have hE2_nn : 0 ≤ mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).normSq) :=
      nonneg_of_mul_nonneg_right hK2_bd.1 (by positivity)
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hE1_nn hE2_nn),
      Real.sq_sqrt (by nlinarith [hK1_bd.1, hK2_bd.1]),
      Real.sq_sqrt (mul_nonneg (div_nonneg hK1_bd.1 (by linarith [hK1_bd.1])) (div_nonneg hK2_bd.1 (by linarith [hK2_bd.1]))),
      Real.sq_sqrt (mul_pos hτ₁_pos hτ₂_pos).le]
    dsimp only [K₁, K₂]
    field_simp [hτ₁_pos.ne', hτ₂_pos.ne', show z.im + K₁ ≠ 0 by linarith [hK1_bd.1],
      show z.im + K₂ ≠ 0 by linarith [hK2_bd.1]]
  have hsqrt_q : Real.sqrt ((K₁ / (z.im + K₁)) * (K₂ / (z.im + K₂))) ≤ q := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by simpa [sq] using mul_le_mul hK1_q hK2_q (div_nonneg hK2_bd.1 (by linarith [hK2_bd.1])) (by positivity)⟩
  rw [him1, him2]
  have hfac_nn : 0 ≤ (τ₁ - τ₂).abs * φ := mul_nonneg (Cx.abs_nonneg _) hφ.le
  calc (τ₁ - τ₂).abs * φ * (cmixExpect p F).abs / Real.sqrt ((z.im + K₁) * (z.im + K₂))
      ≤ (τ₁ - τ₂).abs * φ * Real.sqrt (mixExpect p (fun b g => A b g ^ 2) * mixExpect p (fun b g => B b g ^ 2)) /
          Real.sqrt ((z.im + K₁) * (z.im + K₂)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcm_le hfac_nn) (Real.sqrt_nonneg _)
    _ = (τ₁ - τ₂).abs * (φ * Real.sqrt (mixExpect p (fun b g => A b g ^ 2) * mixExpect p (fun b g => B b g ^ 2)) /
          Real.sqrt ((z.im + K₁) * (z.im + K₂))) := by ring
    _ = (τ₁ - τ₂).abs * (Real.sqrt ((K₁ / (z.im + K₁)) * (K₂ / (z.im + K₂))) / Real.sqrt (τ₁.im * τ₂.im)) := by rw [hsq_id]
    _ ≤ (τ₁ - τ₂).abs * (q / Real.sqrt (τ₁.im * τ₂.im)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsqrt_q (Real.sqrt_nonneg _)) (Cx.abs_nonneg _)
    _ = q * ((τ₁ - τ₂).abs / Real.sqrt (τ₁.im * τ₂.im)) := by ring

/-- Helper: a sequence in `Cx` with geometrically bounded steps `|seq(n+1) - seq(n)| ≤ C * q^n` (`0 ≤ q < 1`)
converges to a limit `τ_lim : Cx`. -/
private lemma exists_tendsto_of_geom_step {seq : ℕ → Cx} {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ n : ℕ, (seq (n + 1) - seq n).abs ≤ C * q ^ n) :
    ∃ τ_lim : Cx, Tendsto (fun n => (seq n).re) atTop (𝓝 τ_lim.re) ∧
      Tendsto (fun n => (seq n).im) atTop (𝓝 τ_lim.im) ∧
      Tendsto (fun n => (seq n - τ_lim).abs) atTop (𝓝 0) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hdist_le : ∀ m n : ℕ, m ≤ n → (seq n - seq m).abs ≤ (C / (1 - q)) * q ^ m := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hsum : (seq (m + k) - seq m).abs ≤ C * ∑ j ∈ Finset.range k, q ^ (m + j) := by
      clear hmn
      induction k with
      | zero => simp [Cx.abs, Cx.normSq]
      | succ k ih =>
        have htri : (seq (m + (k + 1)) - seq m).abs ≤
            (seq (m + k + 1) - seq (m + k)).abs + (seq (m + k) - seq m).abs := by
          have hrew : seq (m + (k + 1)) - seq m = (seq (m + k + 1) - seq (m + k)) + (seq (m + k) - seq m) := by
            rw [Nat.add_assoc]; ring
          rw [hrew]; exact Cx.abs_add_le _ _
        rw [Finset.sum_range_succ, mul_add]
        linarith [hstep (m + k), ih]
    have hgeom : ∑ j ∈ Finset.range k, q ^ (m + j) ≤ q ^ m / (1 - q) := by
      have hfac : ∑ j ∈ Finset.range k, q ^ (m + j) = q ^ m * ∑ j ∈ Finset.range k, q ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => pow_add q m j
      rw [hfac, geom_sum_eq hq1.ne]
      have hrew : (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) := by
        have hne1 : q - 1 ≠ 0 := by linarith
        field_simp [hne1, h1q.ne']; ring
      rw [hrew]
      have h1 : (1 - q ^ k) / (1 - q) ≤ 1 / (1 - q) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 k]) h1q.le
      calc q ^ m * ((1 - q ^ k) / (1 - q)) ≤ q ^ m * (1 / (1 - q)) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0 m)
        _ = q ^ m / (1 - q) := by ring
    calc (seq (m + k) - seq m).abs ≤ C * (q ^ m / (1 - q)) := hsum.trans (mul_le_mul_of_nonneg_left hgeom hC)
      _ = (C / (1 - q)) * q ^ m := by ring
  have hcauchy_coord : ∀ f : Cx → ℝ, (∀ z : Cx, |f z| ≤ z.abs) → (∀ z w : Cx, f (z - w) = f z - f w) →
      CauchySeq (fun n => f (seq n)) := by
    intro f hf_le hf_sub
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hq_lim : Tendsto (fun m : ℕ => (C / (1 - q)) * q ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (C / (1 - q))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hq_lim) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hnn_m : 0 ≤ (C / (1 - q)) * q ^ m := mul_nonneg (div_nonneg hC h1q.le) (pow_nonneg hq0 m)
    have hnn_n : 0 ≤ (C / (1 - q)) * q ^ n := mul_nonneg (div_nonneg hC h1q.le) (pow_nonneg hq0 n)
    have hbd_m : (C / (1 - q)) * q ^ m < ε := by
      have h := hN m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_m] at h; exact h
    have hbd_n : (C / (1 - q)) * q ^ n < ε := by
      have h := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_n] at h; exact h
    rcases le_total m n with h | h
    · rw [abs_sub_comm, ← hf_sub]; exact ((hf_le (seq n - seq m)).trans (hdist_le m n h)).trans_lt hbd_m
    · rw [← hf_sub]; exact ((hf_le (seq m - seq n)).trans (hdist_le n m h)).trans_lt hbd_n
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (hcauchy_coord Cx.re Cx.abs_re_le (fun _ _ => rfl))
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (hcauchy_coord Cx.im Cx.abs_im_le (fun _ _ => rfl))
  refine ⟨⟨u, v⟩, hu, hv, ?_⟩
  unfold Cx.abs Cx.normSq
  have h1 : Tendsto (fun n => ((seq n).re - u) ^ 2 + ((seq n).im - v) ^ 2) atTop (𝓝 ((u - u) ^ 2 + (v - v) ^ 2)) :=
    ((hu.sub (tendsto_const_nhds (x := u))).pow 2).add ((hv.sub (tendsto_const_nhds (x := v))).pow 2)
  have h0 : (u - u) ^ 2 + (v - v) ^ 2 = 0 := by ring
  rw [h0] at h1
  simpa using Real.continuous_sqrt.continuousAt.tendsto.comp h1

/-- Existence and uniqueness of the fixed point `τ(z) ∈ ℂ⁺` of `bulkPhi p W φ β z`. -/
private lemma existsUnique_bulkTau {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z : Cx} (hz : 0 < z.im) :
    ∃! τ : Cx, 0 < τ.im ∧ τ = bulkPhi p W φ β z τ := by
  set q : ℝ := (β ^ 2 * φ * z.im ^ 2 + 1)⁻¹
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := by
    dsimp only [q]; rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hz, mul_pos (sq_pos_of_pos hβ) hφ]
  have huniq : ∀ τ₁ τ₂ : Cx, 0 < τ₁.im → τ₁ = bulkPhi p W φ β z τ₁ →
      0 < τ₂.im → τ₂ = bulkPhi p W φ β z τ₂ → τ₁ = τ₂ := by
    intro τ₁ τ₂ h1 heq1 h2 heq2
    have hge1 : z.im ≤ τ₁.im := by rw [heq1]; exact (bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ h1).1
    have hge2 : z.im ≤ τ₂.im := by rw [heq2]; exact (bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ h2).1
    have hcon := bulkPhi_hyperbolic_contraction hp hp_sum hW_cont hW0 hW1 hφ hβ hz hge1 hge2
    rw [← heq1, ← heq2] at hcon
    have hnn : 0 ≤ (τ₁ - τ₂).abs / Real.sqrt (τ₁.im * τ₂.im) := div_nonneg (Cx.abs_nonneg _) (Real.sqrt_nonneg _)
    have hzero : (τ₁ - τ₂).abs / Real.sqrt (τ₁.im * τ₂.im) = 0 := by nlinarith
    have hden_pos : 0 < Real.sqrt (τ₁.im * τ₂.im) := Real.sqrt_pos.mpr (mul_pos h1 h2)
    exact sub_eq_zero.mp (Cx.abs_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right hden_pos.ne'))
  let seq : ℕ → Cx := fun n => Nat.rec z (fun _ prev => bulkPhi p W φ β z prev) n
  have hseq_im : ∀ n : ℕ, z.im ≤ (seq n).im ∧ (seq n).im ≤ z.im + (β ^ 2 * φ * z.im)⁻¹ := by
    intro n
    induction n with
    | zero =>
      change z.im ≤ z.im ∧ z.im ≤ z.im + (β ^ 2 * φ * z.im)⁻¹
      exact ⟨le_rfl, by linarith [show (0 : ℝ) < (β ^ 2 * φ * z.im)⁻¹ by positivity]⟩
    | succ n ih =>
      have hpos : 0 < (seq n).im := lt_of_lt_of_le hz ih.1
      have hb := bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z) hpos
      refine ⟨hb.1, hb.2.trans ?_⟩
      gcongr; exact ih.1
  set M : ℝ := z.im + (β ^ 2 * φ * z.im)⁻¹
  have hM_pos : 0 < M := by positivity
  set d₀ : ℝ := (seq 1 - seq 0).abs / Real.sqrt ((seq 1).im * (seq 0).im)
  have hd₀_nn : 0 ≤ d₀ := div_nonneg (Cx.abs_nonneg _) (Real.sqrt_nonneg _)
  have hstep_rho : ∀ n : ℕ, (seq (n + 1) - seq n).abs / Real.sqrt ((seq (n + 1)).im * (seq n).im) ≤ q ^ n * d₀ := by
    intro n
    induction n with
    | zero => simp [d₀]
    | succ n ih =>
      have hcon := bulkPhi_hyperbolic_contraction hp hp_sum hW_cont hW0 hW1 hφ hβ hz
        (hseq_im (n + 1)).1 (hseq_im n).1
      calc (seq (n + 2) - seq (n + 1)).abs / Real.sqrt ((seq (n + 2)).im * (seq (n + 1)).im)
          ≤ q * ((seq (n + 1) - seq n).abs / Real.sqrt ((seq (n + 1)).im * (seq n).im)) := hcon
        _ ≤ q * (q ^ n * d₀) := mul_le_mul_of_nonneg_left ih hq_pos.le
        _ = q ^ (n + 1) * d₀ := by rw [pow_succ']; ring
  have hstep_abs : ∀ n : ℕ, (seq (n + 1) - seq n).abs ≤ (M * d₀) * q ^ n := fun n => by
    have hsqrt_le : Real.sqrt ((seq (n + 1)).im * (seq n).im) ≤ M :=
      Real.sqrt_le_iff.mpr ⟨hM_pos.le, by simpa [sq] using mul_le_mul (hseq_im (n + 1)).2 (hseq_im n).2 (lt_of_lt_of_le hz (hseq_im n).1).le hM_pos.le⟩
    have hpos_sq : 0 < Real.sqrt ((seq (n + 1)).im * (seq n).im) :=
      Real.sqrt_pos.mpr (mul_pos (lt_of_lt_of_le hz (hseq_im (n + 1)).1) (lt_of_lt_of_le hz (hseq_im n).1))
    have h1 := (div_le_iff₀ hpos_sq).mp (hstep_rho n)
    calc (seq (n + 1) - seq n).abs ≤ q ^ n * d₀ * Real.sqrt ((seq (n + 1)).im * (seq n).im) := h1
      _ ≤ q ^ n * d₀ * M := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (M * d₀) * q ^ n := by ring
  obtain ⟨τ_lim, _, hv_lim, hlim_abs⟩ := exists_tendsto_of_geom_step (mul_nonneg hM_pos.le hd₀_nn) hq_pos.le hq_lt1 hstep_abs
  have hτ_ge : z.im ≤ τ_lim.im := ge_of_tendsto hv_lim (Eventually.of_forall fun n => (hseq_im n).1)
  have hτ_pos : 0 < τ_lim.im := lt_of_lt_of_le hz hτ_ge
  have hphi_abs : Tendsto (fun n => (bulkPhi p W φ β z (seq n) - bulkPhi p W φ β z τ_lim).abs) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n => (M * q / z.im) * (seq n - τ_lim).abs) atTop (𝓝 0) := by
      simpa using hlim_abs.const_mul (M * q / z.im)
    refine squeeze_zero (fun _ => Cx.abs_nonneg _) (fun n => ?_) hdom
    have hcon := bulkPhi_hyperbolic_contraction hp hp_sum hW_cont hW0 hW1 hφ hβ hz (hseq_im n).1 hτ_ge
    have hτlim_phi := bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z) hτ_pos
    have h2le : (bulkPhi p W φ β z τ_lim).im ≤ M := hτlim_phi.2.trans (by dsimp only [M]; gcongr)
    have hden1_le : Real.sqrt ((bulkPhi p W φ β z (seq n)).im * (bulkPhi p W φ β z τ_lim).im) ≤ M :=
      Real.sqrt_le_iff.mpr ⟨hM_pos.le, by simpa [sq] using mul_le_mul (hseq_im (n + 1)).2 h2le (hz.trans_le hτlim_phi.1).le hM_pos.le⟩
    have hden2_ge : z.im ≤ Real.sqrt ((seq n).im * τ_lim.im) :=
      Real.le_sqrt hz.le (mul_nonneg (hz.trans_le (hseq_im n).1).le hτ_pos.le) |>.mpr
        (by simpa [sq] using mul_le_mul (hseq_im n).1 hτ_ge hz.le (hz.trans_le (hseq_im n).1).le)
    have hden1_pos : 0 < Real.sqrt ((bulkPhi p W φ β z (seq n)).im * (bulkPhi p W φ β z τ_lim).im) :=
      Real.sqrt_pos.mpr (mul_pos (hz.trans_le (hseq_im (n + 1)).1) (hz.trans_le hτlim_phi.1))
    have h1 := (div_le_iff₀ hden1_pos).mp hcon
    have hq_nn : 0 ≤ q * ((seq n - τ_lim).abs / z.im) := mul_nonneg hq_pos.le (div_nonneg (Cx.abs_nonneg _) hz.le)
    have hstep1 : q * ((seq n - τ_lim).abs / Real.sqrt ((seq n).im * τ_lim.im)) ≤ q * ((seq n - τ_lim).abs / z.im) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Cx.abs_nonneg _) hz hden2_ge) hq_pos.le
    calc (bulkPhi p W φ β z (seq n) - bulkPhi p W φ β z τ_lim).abs
        ≤ q * ((seq n - τ_lim).abs / Real.sqrt ((seq n).im * τ_lim.im)) *
            Real.sqrt ((bulkPhi p W φ β z (seq n)).im * (bulkPhi p W φ β z τ_lim).im) := h1
      _ ≤ q * ((seq n - τ_lim).abs / z.im) * M := mul_le_mul hstep1 hden1_le (Real.sqrt_nonneg _) hq_nn
      _ = (M * q / z.im) * (seq n - τ_lim).abs := by ring
  have hfp : τ_lim = bulkPhi p W φ β z τ_lim := by
    have hshift := hlim_abs.comp (tendsto_add_atTop_nat 1)
    have hsum : Tendsto (fun n => ((fun k => (seq k - τ_lim).abs) ∘ (fun k => k + 1)) n +
        (bulkPhi p W φ β z (seq n) - bulkPhi p W φ β z τ_lim).abs) atTop (𝓝 0) := by
      simpa using hshift.add hphi_abs
    have hle_zero : (τ_lim - bulkPhi p W φ β z τ_lim).abs ≤ 0 :=
      ge_of_tendsto hsum (Eventually.of_forall fun n => by
        change (τ_lim - bulkPhi p W φ β z τ_lim).abs ≤
          (bulkPhi p W φ β z (seq n) - τ_lim).abs + (bulkPhi p W φ β z (seq n) - bulkPhi p W φ β z τ_lim).abs
        have htri := Cx.abs_sub_le τ_lim (bulkPhi p W φ β z (seq n)) (bulkPhi p W φ β z τ_lim)
        rwa [Cx.abs_sub_rev τ_lim (bulkPhi p W φ β z (seq n))] at htri)
    exact sub_eq_zero.mp (Cx.abs_eq_zero.mp (le_antisymm hle_zero (Cx.abs_nonneg _)))
  exact ⟨τ_lim, ⟨hτ_pos, hfp⟩, fun τ ⟨hτp, hτeq⟩ => huniq τ τ_lim hτp hτeq hτ_pos hfp⟩

/-- Unique `ℂ⁺` fixed point `τ(z)` of `bulkPhi p W φ β z` (returns `0` outside `ℂ⁺`). -/
noncomputable def bulkTau {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β : ℝ) (z : Cx) : Cx :=
  open Classical in
  if h : ∃ τ : Cx, 0 < τ.im ∧ τ = bulkPhi p W φ β z τ then Classical.choose h else 0

/-- Unique `ℂ⁺` Stieltjes solution `S(z) := -(bulkTau z)⁻¹` on `ℂ⁺`. -/
noncomputable def bulkS {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β : ℝ) (z : Cx) : Cx :=
  -(bulkTau p W φ β z)⁻¹

/-- Derivative kernel `D(τ₁, τ₂) = φ E[W² / ((W - β φ τ₁)(W - β φ τ₂))]`. -/
noncomputable def bulkD {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β : ℝ) (τ₁ τ₂ : Cx) : Cx :=
  Cx.ofReal φ * cmixExpect p (fun b g =>
    Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) *
      (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂)))

private lemma bulkTau_spec {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z : Cx} (hz : 0 < z.im) :
    0 < (bulkTau p W φ β z).im ∧ bulkTau p W φ β z = bulkPhi p W φ β z (bulkTau p W φ β z) := by
  classical
  have hex : ∃ τ : Cx, 0 < τ.im ∧ τ = bulkPhi p W φ β z τ :=
    (existsUnique_bulkTau hp hp_sum hW_cont hW0 hW1 hφ hβ hz).exists
  simp only [bulkTau, dif_pos hex]
  exact Classical.choose_spec hex

private lemma bulkTau_im_ge {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z : Cx} (hz : 0 < z.im) :
    z.im ≤ (bulkTau p W φ β z).im := by
  have hs := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
  rw [hs.2]
  exact (bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ hs.1).1

/-- Equivalence between `τ = bulkPhi z τ` and the effective bulk Stieltjes equation for `s = -τ⁻¹`. -/
private lemma bulkEq_iff_bulkPhi {C k : ℕ} {p : Fin k → ℝ}
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (z : Cx) {s : Cx} (hs : 0 < s.im) :
    (1 + z * s = Cx.ofReal φ * cmixExpect p (fun b g =>
      (s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g)))) ↔
    (-s⁻¹ = bulkPhi p W φ β z (-s⁻¹)) := by
  set τ : Cx := -s⁻¹
  have hs_ne : s ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hs; linarith
  have hτ_im : 0 < τ.im := by
    dsimp only [τ]; rw [Cx.neg_im, Cx.inv_im, neg_div, neg_neg]; exact div_pos hs (Cx.normSq_pos hs_ne)
  have hτ_ne : τ ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hτ_im; linarith
  have hs_eq : s = -τ⁻¹ := by dsimp only [τ]; rw [inv_neg, inv_inv, neg_neg]
  have ha : 0 < β * φ := mul_pos hβ hφ
  have hpg_W : ∀ b, PolyGrowth (C + k) (W b) := fun b =>
    polyGrowth_of_bounded (M := 1) (hW_cont b) zero_le_one fun g => by rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g
  have hpg_K := polyGrowth_bulkKernel hW_cont hW0 hW1 ha hτ_im
  have hpt : ∀ b g,
      τ * ((s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g))) =
        -(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g)) +
          Cx.ofReal (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)) := fun b g => by
    rw [hs_eq, cx_bulk_ratio_eq ha hτ_im]
    have hden2 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha hτ_im
    have hof_a : Cx.ofReal (β * φ) ≠ 0 := fun h0 => ha.ne' (congrArg Cx.re h0)
    have hinv_a : Cx.ofReal (β * φ)⁻¹ = (Cx.ofReal (β * φ))⁻¹ := by
      rw [← one_div, Cx.ofReal_div, Cx.ofReal_one, one_div]
    rw [hinv_a, show Cx.ofReal (W b g ^ 2) = Cx.ofReal (W b g) ^ 2 by rw [sq, sq, Cx.ofReal_mul]]
    apply mul_left_cancel₀ (mul_ne_zero hof_a hden2)
    have h1 : Cx.ofReal (β * φ) * (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
        (τ * (Cx.ofReal (W b g) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))) =
        Cx.ofReal (β * φ) * τ * Cx.ofReal (W b g) := by
      have : (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) * (Cx.ofReal (W b g) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)) =
          Cx.ofReal (W b g) := mul_div_cancel₀ _ hden2
      calc _ = Cx.ofReal (β * φ) * τ * ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
            (Cx.ofReal (W b g) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))) := by ring
        _ = Cx.ofReal (β * φ) * τ * Cx.ofReal (W b g) := by rw [this]
    have h2 : Cx.ofReal (β * φ) * (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
        (-((Cx.ofReal (β * φ))⁻¹ * Cx.ofReal (W b g)) +
          (Cx.ofReal (β * φ))⁻¹ * (Cx.ofReal (W b g) ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))) =
        -(Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) * Cx.ofReal (W b g) + Cx.ofReal (W b g) ^ 2 := by
      have ha_c : Cx.ofReal (β * φ) * (Cx.ofReal (β * φ))⁻¹ = 1 := mul_inv_cancel₀ hof_a
      have hd_c : (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
          (Cx.ofReal (W b g) ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)) = Cx.ofReal (W b g) ^ 2 :=
        mul_div_cancel₀ _ hden2
      calc _ = -((Cx.ofReal (β * φ) * (Cx.ofReal (β * φ))⁻¹) * (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) * Cx.ofReal (W b g)) +
            (Cx.ofReal (β * φ) * (Cx.ofReal (β * φ))⁻¹) * ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) *
              (Cx.ofReal (W b g) ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))) := by ring
        _ = -(Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) * Cx.ofReal (W b g) + Cx.ofReal (W b g) ^ 2 := by
            rw [ha_c, hd_c]; ring
    rw [h1, h2]; ring
  have hpg_L : ∀ b,
      PolyGrowth (C + k) (fun g => ((s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g))).re) ∧
      PolyGrowth (C + k) (fun g => ((s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g))).im) := fun b => by
    set F0 : (Fin (C + k) → ℝ) → Cx := fun g =>
      -(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g)) +
        Cx.ofReal (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))
    have heq_fn : ∀ g, (s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g)) = τ⁻¹ * F0 g := fun g => by
      dsimp only [F0]; rw [← hpt b g, inv_mul_cancel_left₀ hτ_ne]
    have hF0_re : PolyGrowth (C + k) (fun g => (F0 g).re) := by
      have hr : (fun g => (F0 g).re) = fun g => -(β * φ)⁻¹ * W b g +
          (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).re := by
        ext g; dsimp only [F0]; simp
      rw [hr]; exact polyGrowth_add (polyGrowth_const_mul _ (hpg_W b)) (polyGrowth_const_mul _ (hpg_K b).1)
    have hF0_im : PolyGrowth (C + k) (fun g => (F0 g).im) := by
      have hi : (fun g => (F0 g).im) = fun g =>
          (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).im := by
        ext g; dsimp only [F0]; simp
      rw [hi]; exact polyGrowth_const_mul _ (hpg_K b).2.1
    constructor
    · have hr : (fun g => ((s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g))).re) =
          fun g => (τ⁻¹).re * (F0 g).re - (τ⁻¹).im * (F0 g).im := by ext g; rw [heq_fn g, Cx.mul_re]
      rw [hr]; exact polyGrowth_sub (polyGrowth_const_mul _ hF0_re) (polyGrowth_const_mul _ hF0_im)
    · have hi : (fun g => ((s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g))).im) =
          fun g => (τ⁻¹).re * (F0 g).im + (τ⁻¹).im * (F0 g).re := by ext g; rw [heq_fn g, Cx.mul_im]
      rw [hi]; exact polyGrowth_add (polyGrowth_const_mul _ hF0_im) (polyGrowth_const_mul _ hF0_re)
  have hmul_eq : τ * (Cx.ofReal φ * cmixExpect p (fun b g =>
        (s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g)))) =
      bulkPhi p W φ β z τ - z := by
    rw [mul_left_comm, ← cmixExpect_const_mul τ (fun b => (hpg_L b).1) (fun b => (hpg_L b).2),
      cmixExpect_congr hpt]
    have hpg_t1_re : ∀ b, PolyGrowth (C + k) (fun g => (-(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g))).re) := fun b => by
      have hr : (fun g => (-(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g))).re) = fun g => -((β * φ)⁻¹ * W b g) := by ext g; simp
      rw [hr]; exact polyGrowth_neg (polyGrowth_const_mul _ (hpg_W b))
    have hpg_t1_im : ∀ b, PolyGrowth (C + k) (fun g => (-(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g))).im) := fun b => by
      have hi : (fun g => (-(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g))).im) = fun _ => 0 := by ext g; simp
      rw [hi]; exact polyGrowth_const 0
    have hpg_t2_re : ∀ b, PolyGrowth (C + k) (fun g =>
        (Cx.ofReal (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))).re) := fun b => by
      have hr : (fun g => (Cx.ofReal (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))).re) =
          fun g => (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).re := by ext g; simp
      rw [hr]; exact polyGrowth_const_mul _ (hpg_K b).1
    have hpg_t2_im : ∀ b, PolyGrowth (C + k) (fun g =>
        (Cx.ofReal (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))).im) := fun b => by
      have hi : (fun g => (Cx.ofReal (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))).im) =
          fun g => (β * φ)⁻¹ * (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).im := by ext g; simp
      rw [hi]; exact polyGrowth_const_mul _ (hpg_K b).2.1
    rw [cmixExpect_add hpg_t1_re hpg_t1_im hpg_t2_re hpg_t2_im,
      cmixExpect_const_mul (Cx.ofReal (β * φ)⁻¹) (fun b => (hpg_K b).1) (fun b => (hpg_K b).2.1)]
    have ht1 : cmixExpect p (fun b g => -(Cx.ofReal (β * φ)⁻¹ * Cx.ofReal (W b g))) =
        -Cx.ofReal ((β * φ)⁻¹ * mixExpect p W) := by
      ext
      · simp only [cmixExpect, Cx.neg_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, mul_zero, sub_zero]
        have h1 : (fun b g => -((β * φ)⁻¹ * W b g)) = fun b g => (-((β * φ)⁻¹)) * W b g := by ext b g; ring
        rw [h1, mixExpect_const_mul _ hpg_W]; ring
      · simp only [cmixExpect, Cx.neg_im, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, mul_zero, neg_zero]
        unfold mixExpect; simp [gaussExpect_const]
    rw [ht1]
    unfold bulkPhi
    have hφa : Cx.ofReal φ * Cx.ofReal (β * φ)⁻¹ = Cx.ofReal β⁻¹ := by
      rw [← Cx.ofReal_mul]; congr 1; field_simp [hβ.ne', hφ.ne']
    have hφaW : Cx.ofReal φ * Cx.ofReal ((β * φ)⁻¹ * mixExpect p W) = Cx.ofReal (β⁻¹ * mixExpect p W) := by
      rw [← Cx.ofReal_mul]; congr 1; field_simp [hβ.ne', hφ.ne']
    linear_combination -hφaW + hφa * cmixExpect p (fun b g => Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ))
  have hlhs : τ * (1 + z * s) = τ - z := by rw [hs_eq]; field_simp [hτ_ne]; ring
  constructor
  · intro heq
    have h1 : τ * (1 + z * s) = τ * (Cx.ofReal φ * cmixExpect p (fun b g =>
        (s * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + s * Cx.ofReal (W b g)))) := congrArg (τ * ·) heq
    rw [hlhs, hmul_eq] at h1
    linear_combination h1
  · intro heq
    apply mul_left_cancel₀ hτ_ne
    rw [hlhs, hmul_eq]
    linear_combination heq

/-- `bulkS` solves the effective bulk Stieltjes equation uniquely in `ℂ⁺`. -/
lemma bulkS_spec {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z : Cx} (hz : 0 < z.im) :
    0 < (bulkS p W φ β z).im ∧
    1 + z * bulkS p W φ β z = Cx.ofReal φ * cmixExpect p (fun b g =>
      (bulkS p W φ β z * Cx.ofReal (W b g)) / (Cx.ofReal (β * φ) + bulkS p W φ β z * Cx.ofReal (W b g))) := by
  have hτ := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
  have hτ_ne : bulkTau p W φ β z ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hτ; linarith
  have hs_im : 0 < (bulkS p W φ β z).im := by
    unfold bulkS; rw [Cx.neg_im, Cx.inv_im, neg_div, neg_neg]
    exact div_pos hτ.1 (Cx.normSq_pos hτ_ne)
  refine ⟨hs_im, (bulkEq_iff_bulkPhi hW_cont hW0 hW1 hφ hβ z hs_im).mpr ?_⟩
  have hneg_inv : -(bulkS p W φ β z)⁻¹ = bulkTau p W φ β z := by
    unfold bulkS; rw [inv_neg, inv_inv, neg_neg]
  rw [hneg_inv]; exact hτ.2

/-- Fundamental algebraic identity and uniform bound for `bulkD (bulkTau z₁) (bulkTau z₂)` on `{Im z ≥ δ}`. -/
private lemma bulkTau_diff_id_and_D_bound {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) :
    (∀ z₁ z₂ : Cx, 0 < z₁.im → 0 < z₂.im →
      (bulkTau p W φ β z₁ - bulkTau p W φ β z₂) *
        (1 - bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂)) = z₁ - z₂) ∧
    (∀ δ > 0, ∀ z₁ z₂ : Cx, δ ≤ z₁.im → δ ≤ z₂.im →
      (bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂)).abs ≤ (β ^ 2 * φ * δ ^ 2 + 1)⁻¹) := by
  have ha : 0 < β * φ := mul_pos hβ hφ
  constructor
  · intro z₁ z₂ hz₁ hz₂
    have h1 := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz₁
    have h2 := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz₂
    have hphi_sub := bulkPhi_sub_eq p hW_cont hW0 hW1 hφ hβ z₁ (bulkTau p W φ β z₁) (bulkTau p W φ β z₂) h1.1 h2.1
    have hphi_z : bulkPhi p W φ β z₁ (bulkTau p W φ β z₂) - bulkPhi p W φ β z₂ (bulkTau p W φ β z₂) = z₁ - z₂ := by
      unfold bulkPhi; ring
    have hlhs : bulkTau p W φ β z₁ - bulkTau p W φ β z₂ =
        (bulkPhi p W φ β z₁ (bulkTau p W φ β z₁) - bulkPhi p W φ β z₁ (bulkTau p W φ β z₂)) +
        (bulkPhi p W φ β z₁ (bulkTau p W φ β z₂) - bulkPhi p W φ β z₂ (bulkTau p W φ β z₂)) := by
      rw [← h1.2, ← h2.2]; ring
    rw [hphi_sub, hphi_z] at hlhs
    unfold bulkD; linear_combination hlhs
  · intro δ hδ z₁ z₂ hz₁ hz₂
    have hz₁_pos : 0 < z₁.im := lt_of_lt_of_le hδ hz₁
    have hz₂_pos : 0 < z₂.im := lt_of_lt_of_le hδ hz₂
    have h1 := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz₁_pos
    have h2 := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz₂_pos
    set q : ℝ := (β ^ 2 * φ * δ ^ 2 + 1)⁻¹
    let A : Fin k → (Fin (C + k) → ℝ) → ℝ := fun b g => W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z₁).abs
    let B : Fin k → (Fin (C + k) → ℝ) → ℝ := fun b g => W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z₂).abs
    have hpg12 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha h1.1 h2.1
    have hpg21 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha h2.1 h1.1
    have hF_abs_eq : ∀ b g,
        (Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z₁) *
          (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z₂))).abs = A b g * B b g := fun b g => by
      dsimp only [A, B]; rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), Cx.abs_mul, sq, div_mul_div_comm]
    have hD_cs : (bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂)).abs ≤
        Real.sqrt ((φ * mixExpect p (fun b g => A b g ^ 2)) * (φ * mixExpect p (fun b g => B b g ^ 2))) := by
      unfold bulkD; rw [Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ]
      have hcm := abs_cmixExpect_le hp (fun b => (hpg12 b).1) (fun b => (hpg12 b).2.1) (fun b => (hpg12 b).2.2.1)
      rw [mixExpect_congr hF_abs_eq] at hcm
      have hcs := mixExpect_cs hp (fun b => (hpg12 b).2.2.2) (fun b => (hpg21 b).2.2.2)
      refine (mul_le_mul_of_nonneg_left hcm hφ.le).trans (Real.le_sqrt_of_sq_le ?_)
      rw [mul_pow]; nlinarith [sq_nonneg φ]
    have hEA_le : ∀ z : Cx, δ ≤ z.im →
        0 ≤ φ * mixExpect p (fun b g => (W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).abs) ^ 2) ∧
        φ * mixExpect p (fun b g => (W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).abs) ^ 2) ≤ q := by
      intro z hz
      have hz_pos : 0 < z.im := lt_of_lt_of_le hδ hz
      have hspec := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz_pos
      have him := bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z (bulkTau p W φ β z) hspec.1
      rw [← hspec.2] at him
      have hrew : mixExpect p (fun b g => (W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).abs) ^ 2) =
          mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).normSq) :=
        mixExpect_congr fun b g => by rw [div_pow, Cx.abs_sq]
      rw [hrew]
      set K : ℝ := (bulkTau p W φ β z).im - z.im
      have hK_eq : K = (bulkTau p W φ β z).im * (φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).normSq)) := by
        dsimp only [K]; linarith
      have hb := bulkPhi_im_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z) hspec.1
      rw [← hspec.2] at hb
      have hK0 : 0 ≤ K := by dsimp only [K]; linarith [hb.1]
      have hK_le : K ≤ (β ^ 2 * φ * δ)⁻¹ :=
        (show K ≤ (β ^ 2 * φ * (bulkTau p W φ β z).im)⁻¹ by dsimp only [K]; linarith [hb.2]).trans
          (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hz.trans hb.1) (by positivity)))
      have hdiv_eq : φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * bulkTau p W φ β z).normSq) =
          K / (z.im + K) := by
        have hτ_eq : (bulkTau p W φ β z).im = z.im + K := by dsimp only [K]; ring
        rw [eq_div_iff (by linarith [hspec.1, hτ_eq]), mul_comm, ← hτ_eq, ← hK_eq]
      rw [hdiv_eq]
      have hmono_z : K / (z.im + K) ≤ K / (δ + K) :=
        div_le_div_of_nonneg_left hK0 (by linarith) (by linarith)
      refine ⟨div_nonneg hK0 (by linarith), hmono_z.trans ?_⟩
      rw [div_le_iff₀ (by linarith)]
      dsimp only [q]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have hmul : K * (β ^ 2 * φ * δ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hK_le (by positivity : 0 ≤ β ^ 2 * φ * δ)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have hmul_d : K * (β ^ 2 * φ * δ ^ 2) ≤ δ := by
        have := mul_le_mul_of_nonneg_right hmul hδ.le
        linarith [show K * (β ^ 2 * φ * δ) * δ = K * (β ^ 2 * φ * δ ^ 2) by ring]
      linarith
    have hE1 := hEA_le z₁ hz₁
    have hE2 := hEA_le z₂ hz₂
    refine hD_cs.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have hprod := mul_le_mul hE1.2 hE2.2 hE2.1 (by positivity)
    rw [← sq] at hprod
    exact hprod

private lemma bulkTau_lipschitz {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) {z₁ z₂ : Cx} (hz₁ : δ ≤ z₁.im) (hz₂ : δ ≤ z₂.im) :
    (bulkTau p W φ β z₁ - bulkTau p W φ β z₂).abs ≤
      (1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹)⁻¹ * (z₁ - z₂).abs := by
  have hmain := bulkTau_diff_id_and_D_bound hp hp_sum hW_cont hW0 hW1 hφ hβ
  have hq_lt1 : (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hδ, mul_pos (sq_pos_of_pos hβ) hφ]
  have h1q : 0 < 1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ := sub_pos.mpr hq_lt1
  have hD_le := hmain.2 δ hδ z₁ z₂ hz₁ hz₂
  have hlow : 1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ ≤ (1 - bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂)).abs := by
    have htri := Cx.abs_sub_abs_le 1 (bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂))
    rw [show (1 : Cx).abs = 1 by simp [Cx.abs, Cx.normSq]] at htri; linarith
  have hid := congrArg Cx.abs (hmain.1 z₁ z₂ (lt_of_lt_of_le hδ hz₁) (lt_of_lt_of_le hδ hz₂))
  rw [Cx.abs_mul] at hid
  have hmul : (1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹) * (bulkTau p W φ β z₁ - bulkTau p W φ β z₂).abs ≤ (z₁ - z₂).abs := by
    calc _ ≤ (1 - bulkD p W φ β (bulkTau p W φ β z₁) (bulkTau p W φ β z₂)).abs * (bulkTau p W φ β z₁ - bulkTau p W φ β z₂).abs :=
          mul_le_mul_of_nonneg_right hlow (Cx.abs_nonneg _)
      _ = (z₁ - z₂).abs := by rw [mul_comm]; exact hid
  rw [inv_mul_eq_div, le_div_iff₀ h1q, mul_comm]; exact hmul

private lemma bulkD_lipschitz {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) {τ₁ τ₂ τ₃ : Cx}
    (h1 : δ ≤ τ₁.im) (h2 : δ ≤ τ₂.im) (h3 : δ ≤ τ₃.im) :
    (bulkD p W φ β τ₁ τ₃ - bulkD p W φ β τ₂ τ₃).abs ≤
      (β * φ ^ 2 / (β * φ * δ) ^ 3) * (τ₁ - τ₂).abs := by
  have ha : 0 < β * φ := mul_pos hβ hφ
  have h1p : 0 < τ₁.im := lt_of_lt_of_le hδ h1
  have h2p : 0 < τ₂.im := lt_of_lt_of_le hδ h2
  have h3p : 0 < τ₃.im := lt_of_lt_of_le hδ h3
  have hpg13 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha h1p h3p
  have hpg23 := polyGrowth_bulkPairKernel hW_cont hW0 hW1 ha h2p h3p
  unfold bulkD
  rw [← mul_sub, Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ,
    ← cmixExpect_sub (fun b => (hpg13 b).1) (fun b => (hpg13 b).2.1) (fun b => (hpg23 b).1) (fun b => (hpg23 b).2.1)]
  let Diff : Fin k → (Fin (C + k) → ℝ) → Cx := fun b g =>
    Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) * (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₃)) -
    Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂) * (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₃))
  have hden_ge : ∀ (σ : Cx), δ ≤ σ.im → ∀ b g, β * φ * δ ≤ (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * σ).abs := fun σ hσ b g =>
    (mul_le_mul_of_nonneg_left hσ ha.le).trans (cx_sub_ofReal_mul_abs_ge ha (lt_of_lt_of_le hδ hσ))
  have hDiff_abs : ∀ b g, (Diff b g).abs ≤ (β * φ * (τ₁ - τ₂).abs) / (β * φ * δ) ^ 3 := fun b g => by
    have hne1 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha h1p
    have hne2 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha h2p
    have hne3 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha h3p
    have hrew : Diff b g = Cx.ofReal (W b g ^ 2) * (Cx.ofReal (β * φ) * (τ₁ - τ₂)) /
        ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁) *
         (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂) *
         (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₃)) := by
      dsimp only [Diff]; field_simp [hne1, hne2, hne3]; ring
    rw [hrew, Cx.abs_div, Cx.abs_mul, Cx.abs_mul, Cx.abs_ofReal, Cx.abs_ofReal,
      abs_of_nonneg (sq_nonneg _), abs_of_pos ha, Cx.abs_mul, Cx.abs_mul]
    have hnum : W b g ^ 2 * (β * φ * (τ₁ - τ₂).abs) ≤ β * φ * (τ₁ - τ₂).abs := by
      calc W b g ^ 2 * (β * φ * (τ₁ - τ₂).abs) ≤ 1 * (β * φ * (τ₁ - τ₂).abs) :=
            mul_le_mul_of_nonneg_right (by nlinarith [hW0 b g, hW1 b g]) (mul_nonneg ha.le (Cx.abs_nonneg _))
        _ = β * φ * (τ₁ - τ₂).abs := one_mul _
    have hden3 : (β * φ * δ) ^ 3 ≤
        (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).abs *
        (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).abs *
        (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₃).abs := by
      have h12 : (β * φ * δ) ^ 2 ≤ (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₁).abs *
          (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ₂).abs := by
        rw [sq]; exact mul_le_mul (hden_ge τ₁ h1 b g) (hden_ge τ₂ h2 b g) (by positivity) (Cx.abs_nonneg _)
      simpa [pow_succ] using mul_le_mul h12 (hden_ge τ₃ h3 b g) (by positivity) (mul_nonneg (Cx.abs_nonneg _) (Cx.abs_nonneg _))
    exact div_le_div₀ (mul_nonneg ha.le (Cx.abs_nonneg _)) hnum (by positivity) hden3
  have hDiff_re : ∀ b, PolyGrowth (C + k) (fun g => (Diff b g).re) := fun b => polyGrowth_sub (hpg13 b).1 (hpg23 b).1
  have hDiff_im : ∀ b, PolyGrowth (C + k) (fun g => (Diff b g).im) := fun b => polyGrowth_sub (hpg13 b).2.1 (hpg23 b).2.1
  have hDiff_pg_abs : ∀ b, PolyGrowth (C + k) (fun g => (Diff b g).abs) := fun b => by
    have hc : Continuous (fun g => (Diff b g).abs) := by
      unfold Cx.abs Cx.normSq; exact Real.continuous_sqrt.comp (((hDiff_re b).1.pow 2).add ((hDiff_im b).1.pow 2))
    exact polyGrowth_of_bounded (M := (β * φ * (τ₁ - τ₂).abs) / (β * φ * δ) ^ 3) hc
      (div_nonneg (mul_nonneg ha.le (Cx.abs_nonneg _)) (by positivity))
      fun g => by rw [abs_of_nonneg (Cx.abs_nonneg _)]; exact hDiff_abs b g
  have hmono := (abs_cmixExpect_le hp hDiff_re hDiff_im hDiff_pg_abs).trans
    (mixExpect_mono hp hDiff_pg_abs (fun _ => polyGrowth_const _) hDiff_abs)
  rw [mixExpect_const (C := C) hp_sum] at hmono
  calc φ * (cmixExpect p Diff).abs ≤ φ * (β * φ * (τ₁ - τ₂).abs / (β * φ * δ) ^ 3) :=
        mul_le_mul_of_nonneg_left hmono hφ.le
    _ = β * φ ^ 2 / (β * φ * δ) ^ 3 * (τ₁ - τ₂).abs := by ring

/-- Derivative of `bulkS` on `ℂ⁺`: `S'(z) = ((1 - D(τ(z), τ(z))) * τ(z)^2)⁻¹`. -/
noncomputable def bulkS' {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β : ℝ) (z : Cx) : Cx :=
  (1 - bulkD p W φ β (bulkTau p W φ β z) (bulkTau p W φ β z))⁻¹ / (bulkTau p W φ β z) ^ 2

private lemma bulkS_hasCxDerivAt {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) {z : Cx} (hz : 0 < z.im) :
    HasCxDerivAt (bulkS p W φ β) (bulkS' p W φ β z) z := by
  have hmain := bulkTau_diff_id_and_D_bound hp hp_sum hW_cont hW0 hW1 hφ hβ
  set δ : ℝ := z.im / 2
  have hδ : 0 < δ := by positivity
  have hq_lt1 : (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hδ, mul_pos (sq_pos_of_pos hβ) hφ]
  set L : ℝ := (1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹)⁻¹
  have hL_pos : 0 < L := inv_pos.mpr (sub_pos.mpr hq_lt1)
  set τz := bulkTau p W φ β z
  set τ'z : Cx := (1 - bulkD p W φ β τz τz)⁻¹
  have h1D_low : L⁻¹ ≤ (1 - bulkD p W φ β τz τz).abs := by
    have htri := Cx.abs_sub_abs_le 1 (bulkD p W φ β τz τz)
    rw [show (1 : Cx).abs = 1 by simp [Cx.abs, Cx.normSq]] at htri
    have hDb := hmain.2 δ hδ z z (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith)
    dsimp only [L]; rw [inv_inv]; linarith
  have h1D_ne : 1 - bulkD p W φ β τz τz ≠ 0 :=
    Cx.abs_eq_zero.not.mp (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hL_pos) h1D_low))
  have hτ'_abs : τ'z.abs ≤ L := by
    dsimp only [τ'z]; rw [Cx.abs_inv]
    have h := inv_anti₀ (inv_pos.mpr hL_pos) h1D_low; rwa [inv_inv] at h
  have hτ_deriv : HasCxDerivAt (bulkTau p W φ β) τ'z z := by
    intro ε hε
    set C_lip : ℝ := L ^ 2 * (β * φ ^ 2 / (β * φ * δ) ^ 3) * L
    refine ⟨min δ (ε / (C_lip + 1)), lt_min hδ (by positivity), fun w hw => ?_⟩
    have hw_im : δ ≤ w.im := by
      have h1 : |w.im - z.im| < δ := (Cx.abs_im_le (w - z)).trans_lt (hw.trans_le (min_le_left _ _))
      dsimp only [δ] at h1 ⊢; linarith [(abs_lt.mp h1).1]
    have hz_im : δ ≤ z.im := by dsimp only [δ]; linarith
    have hw_pos : 0 < w.im := lt_of_lt_of_le hδ hw_im
    have hτw_im : δ ≤ (bulkTau p W φ β w).im := hw_im.trans (bulkTau_im_ge hp hp_sum hW_cont hW0 hW1 hφ hβ hw_pos)
    have hτz_im : δ ≤ τz.im := hz_im.trans (bulkTau_im_ge hp hp_sum hW_cont hW0 hW1 hφ hβ hz)
    have hrem : bulkTau p W φ β w - τz - τ'z * (w - z) =
        (bulkTau p W φ β w - τz) * τ'z * (bulkD p W φ β (bulkTau p W φ β w) τz - bulkD p W φ β τz τz) := by
      have hid := hmain.1 w z hw_pos hz
      dsimp only [τ'z, τz] at h1D_ne ⊢
      rw [← hid]; field_simp [h1D_ne]; ring
    rw [hrem, Cx.abs_mul, Cx.abs_mul]
    have hb1 : (bulkTau p W φ β w - τz).abs ≤ L * (w - z).abs :=
      bulkTau_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ hw_im hz_im
    have hb2 := bulkD_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ hτw_im hτz_im hτz_im
    have hbd_sq : (bulkTau p W φ β w - τz).abs * τ'z.abs * (bulkD p W φ β (bulkTau p W φ β w) τz - bulkD p W φ β τz τz).abs ≤
        C_lip * (w - z).abs * (w - z).abs := by
      have hs1 := mul_le_mul hb1 hτ'_abs (Cx.abs_nonneg _) (mul_nonneg hL_pos.le (Cx.abs_nonneg _))
      have hs2 := hb2.trans (mul_le_mul_of_nonneg_left hb1 (by positivity))
      calc _ ≤ (L * (w - z).abs) * L * ((β * φ ^ 2 / (β * φ * δ) ^ 3) * (L * (w - z).abs)) :=
            mul_le_mul hs1 hs2 (Cx.abs_nonneg _) (mul_nonneg (mul_nonneg hL_pos.le (Cx.abs_nonneg _)) hL_pos.le)
        _ = C_lip * (w - z).abs * (w - z).abs := by dsimp only [C_lip]; ring
    have hlt_eps : C_lip * (w - z).abs ≤ ε := by
      have h2 : (w - z).abs * (C_lip + 1) < ε := (lt_div_iff₀ (by positivity)).mp (hw.trans_le (min_le_right _ _))
      nlinarith [Cx.abs_nonneg (w - z)]
    exact hbd_sq.trans (mul_le_mul_of_nonneg_right hlt_eps (Cx.abs_nonneg _))
  have hτz_pos : 0 < τz.im := (bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz).1
  have hτz_ne : τz ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hτz_pos; linarith
  have hτz_abs : 0 < τz.abs := Cx.abs_pos hτz_ne
  intro ε hε
  set d₀ : ℝ := τz.abs
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := hτ_deriv (ε * d₀ ^ 2 / 4) (by positivity)
  set C₂ : ℝ := 2 * L ^ 2 / d₀ ^ 3 + 1
  refine ⟨min δ (min δ₁ (min (d₀ / (2 * L)) (ε / (2 * C₂)))),
    lt_min hδ (lt_min hδ₁ (lt_min (by positivity) (by positivity))), fun w hw => ?_⟩
  have hw_im : δ ≤ w.im := by
    have h1 : |w.im - z.im| < δ := (Cx.abs_im_le (w - z)).trans_lt (hw.trans_le (min_le_left _ _))
    dsimp only [δ] at h1 ⊢; linarith [(abs_lt.mp h1).1]
  have hz_im : δ ≤ z.im := by dsimp only [δ]; linarith
  have hτw_lip : (bulkTau p W φ β w - τz).abs ≤ L * (w - z).abs :=
    bulkTau_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ hw_im hz_im
  have hτw_ge : d₀ / 2 ≤ (bulkTau p W φ β w).abs := by
    have h1 := Cx.abs_sub_abs_le τz (bulkTau p W φ β w)
    rw [Cx.abs_sub_rev] at h1
    have h2 : (w - z).abs < d₀ / (2 * L) := hw.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h3 : L * (w - z).abs < d₀ / 2 := by linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * L)).mp h2]
    linarith
  have hτw_ne : bulkTau p W φ β w ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
  have hrem_S : bulkS p W φ β w - bulkS p W φ β z - bulkS' p W φ β z * (w - z) =
      (bulkTau p W φ β w - τz - τ'z * (w - z)) / τz ^ 2 -
      ((bulkTau p W φ β w - τz) * (bulkTau p W φ β w - τz) / (bulkTau p W φ β w * τz ^ 2)) := by
    change -(bulkTau p W φ β w)⁻¹ - -τz⁻¹ - (τ'z / τz ^ 2) * (w - z) = _
    field_simp [hτw_ne, hτz_ne]; ring
  rw [hrem_S]
  have htri := Cx.abs_add_le ((bulkTau p W φ β w - τz - τ'z * (w - z)) / τz ^ 2)
    (-((bulkTau p W φ β w - τz) * (bulkTau p W φ β w - τz) / (bulkTau p W φ β w * τz ^ 2)))
  rw [← sub_eq_add_neg, Cx.abs_neg] at htri
  have ht1 : ((bulkTau p W φ β w - τz - τ'z * (w - z)) / τz ^ 2).abs ≤ (ε / 2) * (w - z).abs := by
    rw [Cx.abs_div, sq, Cx.abs_mul]
    have h1 := hδ₁_prop w (hw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    calc (bulkTau p W φ β w - τz - τ'z * (w - z)).abs / (d₀ * d₀)
        ≤ (ε * d₀ ^ 2 / 4 * (w - z).abs) / (d₀ * d₀) := div_le_div_of_nonneg_right h1 (by positivity)
      _ = (ε / 4) * (w - z).abs := by field_simp [hτz_abs.ne']
      _ ≤ (ε / 2) * (w - z).abs := by nlinarith [Cx.abs_nonneg (w - z)]
  have ht2 : ((bulkTau p W φ β w - τz) * (bulkTau p W φ β w - τz) / (bulkTau p W φ β w * τz ^ 2)).abs ≤ (ε / 2) * (w - z).abs := by
    rw [Cx.abs_div, Cx.abs_mul, Cx.abs_mul, sq, Cx.abs_mul]
    have hnum := mul_le_mul hτw_lip hτw_lip (Cx.abs_nonneg _) (mul_nonneg hL_pos.le (Cx.abs_nonneg _))
    have hden : d₀ ^ 3 / 2 ≤ (bulkTau p W φ β w).abs * (d₀ * d₀) := by
      linarith [mul_le_mul_of_nonneg_right hτw_ge (by positivity : 0 ≤ d₀ * d₀)]
    have hlt_w : (w - z).abs < ε / (2 * C₂) := hw.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hcoef : 2 * L ^ 2 / d₀ ^ 3 ≤ C₂ := by dsimp only [C₂]; linarith
    have hnum_nn : 0 ≤ (L * (w - z).abs) * (L * (w - z).abs) :=
      mul_nonneg (mul_nonneg hL_pos.le (Cx.abs_nonneg _)) (mul_nonneg hL_pos.le (Cx.abs_nonneg _))
    calc (bulkTau p W φ β w - τz).abs * (bulkTau p W φ β w - τz).abs / ((bulkTau p W φ β w).abs * (d₀ * d₀))
        ≤ (L * (w - z).abs) * (L * (w - z).abs) / (d₀ ^ 3 / 2) := div_le_div₀ hnum_nn hnum (by positivity) hden
      _ = (2 * L ^ 2 / d₀ ^ 3) * (w - z).abs * (w - z).abs := by field_simp [hτz_abs.ne']
      _ ≤ C₂ * (ε / (2 * C₂)) * (w - z).abs :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcoef hlt_w.le (Cx.abs_nonneg _) (by positivity)) (Cx.abs_nonneg _)
      _ = (ε / 2) * (w - z).abs := by field_simp [show C₂ ≠ 0 by positivity]
  linarith

private lemma bulkS_and_deriv_continuousOn {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) :
    ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).re) {q | 0 < q.2} ∧
    ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).im) {q | 0 < q.2} ∧
    ContinuousOn (fun q : ℝ × ℝ => (bulkS' p W φ β ⟨q.1, q.2⟩).re) {q | 0 < q.2} ∧
    ContinuousOn (fun q : ℝ × ℝ => (bulkS' p W φ β ⟨q.1, q.2⟩).im) {q | 0 < q.2} := by
  have hmain := bulkTau_diff_id_and_D_bound hp hp_sum hW_cont hW0 hW1 hφ hβ
  have hdz_le : ∀ q q₀ : ℝ × ℝ, (Cx.mk q.1 q.2 - Cx.mk q₀.1 q₀.2).abs ≤ 2 * dist q q₀ := fun q q₀ => by
    rw [Cx.abs, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    unfold Cx.normSq; simp only [Cx.sub_re, Cx.sub_im]
    have hq1 : |q.1 - q₀.1| ≤ dist q q₀ := by rw [← Real.dist_eq]; exact le_max_left _ _
    have hq2 : |q.2 - q₀.2| ≤ dist q q₀ := by rw [← Real.dist_eq]; exact le_max_right _ _
    have s1 : (q.1 - q₀.1) ^ 2 ≤ dist q q₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq1 2
    have s2 : (q.2 - q₀.2) ^ 2 ≤ dist q q₀ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq2 2
    nlinarith
  -- Continuity of bulkTau
  have hτ_cont : ContinuousOn (fun q : ℝ × ℝ => (bulkTau p W φ β ⟨q.1, q.2⟩).re) {q | 0 < q.2} ∧
      ContinuousOn (fun q : ℝ × ℝ => (bulkTau p W φ β ⟨q.1, q.2⟩).im) {q | 0 < q.2} := by
    have hpt : ∀ q₀ : ℝ × ℝ, 0 < q₀.2 →
        ContinuousWithinAt (fun q : ℝ × ℝ => (bulkTau p W φ β ⟨q.1, q.2⟩).re) {q | 0 < q.2} q₀ ∧
        ContinuousWithinAt (fun q : ℝ × ℝ => (bulkTau p W φ β ⟨q.1, q.2⟩).im) {q | 0 < q.2} q₀ := by
      intro q₀ hq₀
      set δ := q₀.2 / 2; have hδ : 0 < δ := by positivity
      have hq_lt1 : (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hδ, mul_pos (sq_pos_of_pos hβ) hφ]
      set L := (1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹)⁻¹; have hL_pos : 0 < L := inv_pos.mpr (sub_pos.mpr hq_lt1)
      have hbd : ∀ q : ℝ × ℝ, dist q q₀ < δ → (bulkTau p W φ β ⟨q.1, q.2⟩ - bulkTau p W φ β ⟨q₀.1, q₀.2⟩).abs ≤ (2 * L) * dist q q₀ := fun q hq => by
        have hq2 : |q.2 - q₀.2| ≤ dist q q₀ := by rw [← Real.dist_eq]; exact le_max_right _ _
        have h1 := bulkTau_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ (z₁ := ⟨q.1, q.2⟩) (z₂ := ⟨q₀.1, q₀.2⟩)
          (by dsimp only [δ] at hq ⊢; linarith [(abs_le.mp hq2).1]) (by dsimp only [δ]; linarith)
        calc _ ≤ L * (2 * dist q q₀) := h1.trans (mul_le_mul_of_nonneg_left (hdz_le q q₀) hL_pos.le)
          _ = (2 * L) * dist q q₀ := by ring
      constructor <;> (rw [Metric.continuousWithinAt_iff]; intro ε hε; refine ⟨min δ (ε / (2 * L + 1)), lt_min hδ (by positivity), fun q _ hq => ?_⟩; rw [Real.dist_eq])
      · have h1 := (Cx.abs_re_le _).trans (hbd q (hq.trans_le (min_le_left _ _)))
        have h2 : dist q q₀ * (2 * L + 1) < ε := (lt_div_iff₀ (by positivity)).mp (hq.trans_le (min_le_right _ _))
        rw [← Cx.sub_re]; nlinarith [dist_nonneg (x := q) (y := q₀)]
      · have h1 := (Cx.abs_im_le _).trans (hbd q (hq.trans_le (min_le_left _ _)))
        have h2 : dist q q₀ * (2 * L + 1) < ε := (lt_div_iff₀ (by positivity)).mp (hq.trans_le (min_le_right _ _))
        rw [← Cx.sub_im]; nlinarith [dist_nonneg (x := q) (y := q₀)]
    exact ⟨fun q hq => (hpt q hq).1, fun q hq => (hpt q hq).2⟩
  -- Continuity of bulkS = -(bulkTau)⁻¹
  have hτ_ns_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 < q.2} → (bulkTau p W φ β ⟨q.1, q.2⟩).normSq ≠ 0 := fun q hq =>
    (Cx.normSq_pos fun h0 => by
      have hpos := (bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨q.1, q.2⟩) (Set.mem_setOf_eq.mp hq)).1
      rw [h0, Cx.zero_im] at hpos; linarith).ne'
  have hτ_ns_cont : ContinuousOn (fun q : ℝ × ℝ => (bulkTau p W φ β ⟨q.1, q.2⟩).normSq) {q | 0 < q.2} :=
    (hτ_cont.1.pow 2).add (hτ_cont.2.pow 2)
  have hS_re : ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).re) {q | 0 < q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).re) = fun q => -((bulkTau p W φ β ⟨q.1, q.2⟩).re / (bulkTau p W φ β ⟨q.1, q.2⟩).normSq) := by
      ext q; unfold bulkS; simp
    rw [heq]; exact (hτ_cont.1.div hτ_ns_cont hτ_ns_ne).neg
  have hS_im : ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).im) {q | 0 < q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β ⟨q.1, q.2⟩).im) = fun q => (bulkTau p W φ β ⟨q.1, q.2⟩).im / (bulkTau p W φ β ⟨q.1, q.2⟩).normSq := by
      ext q; unfold bulkS; simp [neg_div]
    rw [heq]; exact hτ_cont.2.div hτ_ns_cont hτ_ns_ne
  -- Continuity of D(τ, τ)
  have hD_cont : ContinuousOn (fun q : ℝ × ℝ => (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).re) {q | 0 < q.2} ∧
      ContinuousOn (fun q : ℝ × ℝ => (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).im) {q | 0 < q.2} := by
    have hsym : ∀ a b : Cx, bulkD p W φ β a b = bulkD p W φ β b a := fun a b => by
      unfold bulkD; congr 1; exact cmixExpect_congr fun _ _ => by ring
    have hpt : ∀ q₀ : ℝ × ℝ, 0 < q₀.2 →
        ContinuousWithinAt (fun q : ℝ × ℝ => (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).re) {q | 0 < q.2} q₀ ∧
        ContinuousWithinAt (fun q : ℝ × ℝ => (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).im) {q | 0 < q.2} q₀ := by
      intro q₀ hq₀
      set δ := q₀.2 / 2; have hδ : 0 < δ := by positivity
      have hq_lt1 : (β ^ 2 * φ * δ ^ 2 + 1)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hδ, mul_pos (sq_pos_of_pos hβ) hφ]
      set L := (1 - (β ^ 2 * φ * δ ^ 2 + 1)⁻¹)⁻¹; have hL_pos : 0 < L := inv_pos.mpr (sub_pos.mpr hq_lt1)
      set K := 4 * L * (β * φ ^ 2 / (β * φ * δ) ^ 3)
      have hbd : ∀ q : ℝ × ℝ, dist q q₀ < δ →
          (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩) -
           bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q₀.1, q₀.2⟩)).abs ≤ K * dist q q₀ := fun q hq => by
        have hq2 : |q.2 - q₀.2| ≤ dist q q₀ := by rw [← Real.dist_eq]; exact le_max_right _ _
        have hq2_ge : δ ≤ q.2 := by dsimp only [δ] at hq ⊢; linarith [(abs_le.mp hq2).1]
        have hτq := hq2_ge.trans (bulkTau_im_ge hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨q.1, q.2⟩) (lt_of_lt_of_le hδ hq2_ge))
        have hτ0 := (show δ ≤ q₀.2 by dsimp only [δ]; linarith).trans (bulkTau_im_ge hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨q₀.1, q₀.2⟩) hq₀)
        have htri := Cx.abs_sub_le
          (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩))
          (bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩))
          (bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q₀.1, q₀.2⟩))
        have hs1 := bulkD_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ hτq hτ0 hτq
        have hs2 : (bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩) -
            bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q₀.1, q₀.2⟩)).abs ≤
            (β * φ ^ 2 / (β * φ * δ) ^ 3) * (bulkTau p W φ β ⟨q.1, q.2⟩ - bulkTau p W φ β ⟨q₀.1, q₀.2⟩).abs := by
          rw [hsym (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)]
          exact bulkD_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ hτq hτ0 hτ0
        have hτ_d := (bulkTau_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hδ (z₁ := ⟨q.1, q.2⟩) (z₂ := ⟨q₀.1, q₀.2⟩)
          hq2_ge (by dsimp only [δ]; linarith)).trans (mul_le_mul_of_nonneg_left (hdz_le q q₀) hL_pos.le)
        have h2 : (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩) -
            bulkD p W φ β (bulkTau p W φ β ⟨q₀.1, q₀.2⟩) (bulkTau p W φ β ⟨q₀.1, q₀.2⟩)).abs ≤
            2 * (β * φ ^ 2 / (β * φ * δ) ^ 3) * (bulkTau p W φ β ⟨q.1, q.2⟩ - bulkTau p W φ β ⟨q₀.1, q₀.2⟩).abs := by
          linarith
        calc _ ≤ 2 * (β * φ ^ 2 / (β * φ * δ) ^ 3) * (L * (2 * dist q q₀)) :=
              h2.trans (mul_le_mul_of_nonneg_left hτ_d (by positivity))
          _ = K * dist q q₀ := by dsimp only [K]; ring
      constructor <;> (rw [Metric.continuousWithinAt_iff]; intro ε hε; refine ⟨min δ (ε / (K + 1)), lt_min hδ (by positivity), fun q _ hq => ?_⟩; rw [Real.dist_eq])
      · have h1 := (Cx.abs_re_le _).trans (hbd q (hq.trans_le (min_le_left _ _)))
        have h2 : dist q q₀ * (K + 1) < ε := (lt_div_iff₀ (by positivity)).mp (hq.trans_le (min_le_right _ _))
        rw [← Cx.sub_re]; nlinarith [dist_nonneg (x := q) (y := q₀)]
      · have h1 := (Cx.abs_im_le _).trans (hbd q (hq.trans_le (min_le_left _ _)))
        have h2 : dist q q₀ * (K + 1) < ε := (lt_div_iff₀ (by positivity)).mp (hq.trans_le (min_le_right _ _))
        rw [← Cx.sub_im]; nlinarith [dist_nonneg (x := q) (y := q₀)]
    exact ⟨fun q hq => (hpt q hq).1, fun q hq => (hpt q hq).2⟩
  -- Assemble S' = ((1 - D) * τ^2)⁻¹
  have hden_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 < q.2} →
      ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
        (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).normSq ≠ 0 := fun q hq => by
    have hq_pos : 0 < q.2 := Set.mem_setOf_eq.mp hq
    have hD_lt : (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).abs < 1 :=
      (hmain.2 q.2 hq_pos ⟨q.1, q.2⟩ ⟨q.1, q.2⟩ le_rfl le_rfl).trans_lt
        (by rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hq_pos, mul_pos (sq_pos_of_pos hβ) hφ])
    have h1D_ne : 1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩) ≠ 0 := fun h0 => by
      have heq : bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩) = 1 := by linear_combination -h0
      rw [heq, show (1 : Cx).abs = 1 by simp [Cx.abs, Cx.normSq]] at hD_lt; linarith
    have hτ_ne : bulkTau p W φ β ⟨q.1, q.2⟩ ≠ 0 := fun h0 => by
      have hpos := (bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨q.1, q.2⟩) hq_pos).1
      rw [h0, Cx.zero_im] at hpos; linarith
    exact (Cx.normSq_pos (mul_ne_zero h1D_ne (pow_ne_zero 2 hτ_ne))).ne'
  have hP_re : ContinuousOn (fun q : ℝ × ℝ => ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
      (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).re) {q | 0 < q.2} := by
    have heq : (fun q : ℝ × ℝ => ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
        (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).re) =
        fun q => (1 - (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).re) *
          ((bulkTau p W φ β ⟨q.1, q.2⟩).re ^ 2 - (bulkTau p W φ β ⟨q.1, q.2⟩).im ^ 2) -
          (-(bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).im) *
          (2 * ((bulkTau p W φ β ⟨q.1, q.2⟩).re * (bulkTau p W φ β ⟨q.1, q.2⟩).im)) := by
      ext q; rw [sq]; simp only [Cx.mul_re, Cx.mul_im, Cx.sub_re, Cx.sub_im, Cx.one_re, Cx.one_im, zero_sub]; ring
    rw [heq]
    exact ((continuousOn_const.sub hD_cont.1).mul ((hτ_cont.1.pow 2).sub (hτ_cont.2.pow 2))).sub
      (hD_cont.2.neg.mul (continuousOn_const.mul (hτ_cont.1.mul hτ_cont.2)))
  have hP_im : ContinuousOn (fun q : ℝ × ℝ => ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
      (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).im) {q | 0 < q.2} := by
    have heq : (fun q : ℝ × ℝ => ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
        (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).im) =
        fun q => (1 - (bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).re) *
          (2 * ((bulkTau p W φ β ⟨q.1, q.2⟩).re * (bulkTau p W φ β ⟨q.1, q.2⟩).im)) +
          (-(bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)).im) *
          ((bulkTau p W φ β ⟨q.1, q.2⟩).re ^ 2 - (bulkTau p W φ β ⟨q.1, q.2⟩).im ^ 2) := by
      ext q; rw [sq]; simp only [Cx.mul_re, Cx.mul_im, Cx.sub_re, Cx.sub_im, Cx.one_re, Cx.one_im, zero_sub]; ring
    rw [heq]
    exact ((continuousOn_const.sub hD_cont.1).mul (continuousOn_const.mul (hτ_cont.1.mul hτ_cont.2))).add
      (hD_cont.2.neg.mul ((hτ_cont.1.pow 2).sub (hτ_cont.2.pow 2)))
  have hP_ns := (hP_re.pow 2).add (hP_im.pow 2)
  have hS'_eq : ∀ q : ℝ × ℝ, bulkS' p W φ β ⟨q.1, q.2⟩ =
      ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) *
        (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2)⁻¹ := fun q => by
    unfold bulkS'; rw [div_eq_mul_inv, mul_inv]
  refine ⟨hS_re, hS_im, ?_, ?_⟩
  · have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β ⟨q.1, q.2⟩).re) = fun q =>
        ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) * (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).re /
        ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) * (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).normSq := by
      ext q; rw [hS'_eq q, Cx.inv_re]
    rw [heq]; exact hP_re.div hP_ns hden_ne
  · have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β ⟨q.1, q.2⟩).im) = fun q =>
        -(((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) * (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).im) /
        ((1 - bulkD p W φ β (bulkTau p W φ β ⟨q.1, q.2⟩) (bulkTau p W φ β ⟨q.1, q.2⟩)) * (bulkTau p W φ β ⟨q.1, q.2⟩) ^ 2).normSq := by
      ext q; rw [hS'_eq q, Cx.inv_im]
    rw [heq]; exact hP_im.neg.div hP_ns hden_ne

/-- Uniform tail bounds on `bulkS` on `ℂ⁺`: `|S(z)| ≤ (1 + √φ)/|z|`, and for `|z| ≥ R₁`:
`|1 + z S(z)| ≤ C₁ / |z|` and `Im S(x + iη) ≤ 2 (1 + √φ)^2 η / |z|^2`. -/
private lemma bulkS_tail_bounds {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) :
    let R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
    (∀ z : Cx, 0 < z.im → (bulkS p W φ β z).abs ≤ (1 + Real.sqrt φ) / z.abs) ∧
    (∀ z : Cx, 0 < z.im → R₁ ≤ z.abs →
      (1 + z * bulkS p W φ β z).abs ≤ (2 * (1 + Real.sqrt φ) / β) / z.abs ∧
      (bulkS p W φ β z).im ≤ 2 * (1 + Real.sqrt φ) ^ 2 * z.im / z.normSq) := by
  intro R₁
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  have hglobal : ∀ z : Cx, 0 < z.im → (bulkS p W φ β z).abs ≤ (1 + Real.sqrt φ) / z.abs := by
    intro z hz
    have hτ := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
    have hS := bulkS_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
    set s := bulkS p W φ β z
    set τ := bulkTau p W φ β z
    have him := bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z τ hτ.1
    rw [← hτ.2] at him
    have hE2_le1 : φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) ≤ 1 := by
      have h1 : τ.im * (φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq)) ≤ τ.im * 1 := by
        linarith
      exact le_of_mul_le_mul_left h1 hτ.1
    let G : Fin k → (Fin (C + k) → ℝ) → Cx := fun b g =>
      (s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))
    have hG_eq : ∀ b g, G b g = Cx.ofReal (W b g) / (Cx.ofReal (W b g) - Cx.ofReal a * τ) := fun b g =>
      cx_bulk_ratio_eq ha hτ.1
    have hG_abs : ∀ b g, (G b g).abs = W b g / (Cx.ofReal (W b g) - Cx.ofReal a * τ).abs := fun b g => by
      rw [hG_eq b g, Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (hW0 b g)]
    have hG_pg : ∀ b, PolyGrowth (C + k) (fun g => (G b g).re) ∧ PolyGrowth (C + k) (fun g => (G b g).im) ∧
        PolyGrowth (C + k) (fun g => (G b g).abs) := fun b => by
      have hden_ne : ∀ g, (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq ≠ 0 := fun g =>
        (Cx.normSq_pos (cx_sub_ofReal_mul_ne_zero ha hτ.1)).ne'
      have hden_cont : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) := by
        have heq : (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) =
            fun g => (W b g - a * τ.re) ^ 2 + (a * τ.im) ^ 2 := by ext g; unfold Cx.normSq; simp
        rw [heq]; exact (((hW_cont b).sub continuous_const).pow 2).add continuous_const
      have hτ_im : 0 < τ.im := hτ.1
      have hbd : ∀ g, (G b g).abs ≤ (a * τ.im)⁻¹ := fun g => by
        rw [hG_abs b g, ← one_div]
        exact div_le_div₀ zero_le_one (hW1 b g) (by positivity) (cx_sub_ofReal_mul_abs_ge ha hτ_im)
      have hcre : Continuous (fun g => (G b g).re) := by
        have heq : (fun g => (G b g).re) = fun g => W b g * (W b g - a * τ.re) / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq := by
          ext g; rw [hG_eq b g, Cx.div_re]; simp
        rw [heq]; exact ((hW_cont b).mul ((hW_cont b).sub continuous_const)).div hden_cont hden_ne
      have hcim : Continuous (fun g => (G b g).im) := by
        have heq : (fun g => (G b g).im) = fun g => W b g * (a * τ.im) / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq := by
          ext g; rw [hG_eq b g, Cx.div_im]; simp
        rw [heq]; exact ((hW_cont b).mul continuous_const).div hden_cont hden_ne
      have hcabs : Continuous (fun g => (G b g).abs) := by
        unfold Cx.abs Cx.normSq; exact Real.continuous_sqrt.comp ((hcre.pow 2).add (hcim.pow 2))
      exact ⟨polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcre (by positivity) fun g => (Cx.abs_re_le _).trans (hbd g),
        polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcim (by positivity) fun g => (Cx.abs_im_le _).trans (hbd g),
        polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hcabs (by positivity) fun g => by rw [abs_of_nonneg (Cx.abs_nonneg _)]; exact hbd g⟩
    have h1zs : (1 + z * s).abs ≤ Real.sqrt φ := by
      have heq := congrArg Cx.abs hS.2
      rw [Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ] at heq
      rw [heq]
      have h1 := abs_cmixExpect_le hp (fun b => (hG_pg b).1) (fun b => (hG_pg b).2.1) (fun b => (hG_pg b).2.2)
      have hcs := mixExpect_cs hp (fun b => (hG_pg b).2.2) (fun _ => polyGrowth_const (1 : ℝ))
      simp only [mul_one, one_pow] at hcs
      rw [mixExpect_const (C := C) hp_sum 1, mul_one] at hcs
      have hG2_eq : mixExpect p (fun b g => (G b g).abs ^ 2) =
          mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) :=
        mixExpect_congr fun b g => by rw [hG_abs b g, div_pow, Cx.abs_sq]
      rw [hG2_eq] at hcs
      have h1' : (cmixExpect p G).abs ^ 2 ≤ mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) :=
        (pow_le_pow_left₀ (Cx.abs_nonneg _) h1 2).trans hcs
      exact Real.le_sqrt_of_sq_le (by rw [mul_pow]; nlinarith [hE2_le1])
    have hzs : (z * s).abs ≤ 1 + Real.sqrt φ := by
      have htri := Cx.abs_add_le (1 + z * s) (-1)
      have hrew : (1 + z * s) + (-1) = z * s := by ring
      rw [hrew, Cx.abs_neg, show (1 : Cx).abs = 1 by simp [Cx.abs, Cx.normSq]] at htri
      linarith
    rw [Cx.abs_mul] at hzs
    have hz_pos : 0 < z.abs := Cx.abs_pos fun h0 => by rw [h0, Cx.zero_im] at hz; linarith
    rw [le_div_iff₀ hz_pos, mul_comm]; exact hzs
  refine ⟨hglobal, fun z hz hzR => ?_⟩
  set s := bulkS p W φ β z
  set τ := bulkTau p W φ β z
  have hτ := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
  have hS := bulkS_spec hp hp_sum hW_cont hW0 hW1 hφ hβ hz
  have hs_le : s.abs ≤ (1 + Real.sqrt φ) / z.abs := hglobal z hz
  have hz_pos : 0 < z.abs := lt_of_lt_of_le (by dsimp only [R₁]; positivity) hzR
  have hR1_big : 2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / a ≤ z.abs :=
    (le_trans (by linarith) (le_max_right 2 _)).trans hzR
  have hs_half : s.abs ≤ a / 2 := by
    have h1 : 2 * (1 + Real.sqrt φ) / a ≤ z.abs := by
      have hnum : 2 * (1 + Real.sqrt φ) ≤ 2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) := by
        nlinarith [Real.sqrt_nonneg φ, Real.sqrt_nonneg (2 * φ)]
      exact (div_le_div_of_nonneg_right hnum ha.le).trans hR1_big
    have h2 : 2 * (1 + Real.sqrt φ) ≤ z.abs * a := (div_le_iff₀ ha).mp h1
    have h3 : (1 + Real.sqrt φ) / z.abs ≤ a / 2 := by rw [div_le_div_iff₀ hz_pos two_pos]; linarith
    exact hs_le.trans h3
  have hasw_ge : ∀ b g, a / 2 ≤ (Cx.ofReal a + s * Cx.ofReal (W b g)).abs := fun b g => by
    have htri := Cx.abs_sub_abs_le (Cx.ofReal a) (-(s * Cx.ofReal (W b g)))
    rw [sub_neg_eq_add, Cx.abs_neg, Cx.abs_ofReal, abs_of_pos ha, Cx.abs_mul, Cx.abs_ofReal,
      abs_of_nonneg (hW0 b g)] at htri
    have hsw : s.abs * W b g ≤ a / 2 := by
      calc s.abs * W b g ≤ (a / 2) * 1 := mul_le_mul hs_half (hW1 b g) (hW0 b g) (by positivity)
        _ = a / 2 := mul_one _
    linarith
  let G : Fin k → (Fin (C + k) → ℝ) → Cx := fun b g =>
    (s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))
  have hG_bd : ∀ b g, (G b g).abs ≤ 2 * s.abs / a := fun b g => by
    dsimp only [G]
    rw [Cx.abs_div, Cx.abs_mul, Cx.abs_ofReal, abs_of_nonneg (hW0 b g)]
    have hnum : s.abs * W b g ≤ s.abs := by
      calc s.abs * W b g ≤ s.abs * 1 := mul_le_mul_of_nonneg_left (hW1 b g) (Cx.abs_nonneg _)
        _ = s.abs := mul_one _
    calc s.abs * W b g / (Cx.ofReal a + s * Cx.ofReal (W b g)).abs
        ≤ s.abs / (a / 2) := div_le_div₀ (Cx.abs_nonneg _) hnum (by positivity) (hasw_ge b g)
      _ = 2 * s.abs / a := by field_simp [ha.ne']
  have hG_abs_tau : ∀ b g, (G b g).abs = W b g / (Cx.ofReal (W b g) - Cx.ofReal a * τ).abs := fun b g => by
    have hrew : G b g = Cx.ofReal (W b g) / (Cx.ofReal (W b g) - Cx.ofReal a * τ) := cx_bulk_ratio_eq ha hτ.1
    rw [hrew, Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (hW0 b g)]
  have hG_pg : ∀ b, PolyGrowth (C + k) (fun g => (G b g).re) ∧ PolyGrowth (C + k) (fun g => (G b g).im) ∧
      PolyGrowth (C + k) (fun g => (G b g).abs) := fun b => by
    have hden_cont : Continuous (fun g => (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq) := by
      have heq : (fun g => (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq) =
          fun g => (a + s.re * W b g) ^ 2 + (s.im * W b g) ^ 2 := by ext g; unfold Cx.normSq; simp
      rw [heq]; exact ((continuous_const.add (continuous_const.mul (hW_cont b))).pow 2).add
        ((continuous_const.mul (hW_cont b)).pow 2)
    have hden_ne : ∀ g, (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq ≠ 0 := fun g =>
      (Cx.normSq_pos (Cx.abs_eq_zero.not.mp (ne_of_gt (lt_of_lt_of_le (by positivity) (hasw_ge b g))))).ne'
    have hcre : Continuous (fun g => (G b g).re) := by
      have heq : (fun g => (G b g).re) = fun g => ((s.re * W b g) * (a + s.re * W b g) + (s.im * W b g) * (s.im * W b g)) /
          (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq := by ext g; dsimp only [G]; rw [Cx.div_re]; simp
      rw [heq]; exact (((continuous_const.mul (hW_cont b)).mul (continuous_const.add (continuous_const.mul (hW_cont b)))).add
        ((continuous_const.mul (hW_cont b)).mul (continuous_const.mul (hW_cont b)))).div hden_cont hden_ne
    have hcim : Continuous (fun g => (G b g).im) := by
      have heq : (fun g => (G b g).im) = fun g => ((s.im * W b g) * (a + s.re * W b g) - (s.re * W b g) * (s.im * W b g)) /
          (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq := by ext g; dsimp only [G]; rw [Cx.div_im]; simp
      rw [heq]; exact (((continuous_const.mul (hW_cont b)).mul (continuous_const.add (continuous_const.mul (hW_cont b)))).sub
        ((continuous_const.mul (hW_cont b)).mul (continuous_const.mul (hW_cont b)))).div hden_cont hden_ne
    have hcabs : Continuous (fun g => (G b g).abs) := by
      unfold Cx.abs Cx.normSq; exact Real.continuous_sqrt.comp ((hcre.pow 2).add (hcim.pow 2))
    have hMnn : 0 ≤ 2 * s.abs / a := div_nonneg (mul_nonneg two_pos.le (Cx.abs_nonneg _)) ha.le
    exact ⟨polyGrowth_of_bounded (M := 2 * s.abs / a) hcre hMnn fun g => (Cx.abs_re_le _).trans (hG_bd b g),
      polyGrowth_of_bounded (M := 2 * s.abs / a) hcim hMnn fun g => (Cx.abs_im_le _).trans (hG_bd b g),
      polyGrowth_of_bounded (M := 2 * s.abs / a) hcabs hMnn fun g => by rw [abs_of_nonneg (Cx.abs_nonneg _)]; exact hG_bd b g⟩
  constructor
  · have heq := congrArg Cx.abs hS.2
    rw [Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ] at heq
    rw [heq]
    have h1 := (abs_cmixExpect_le hp (fun b => (hG_pg b).1) (fun b => (hG_pg b).2.1) (fun b => (hG_pg b).2.2)).trans
      (mixExpect_mono hp (fun b => (hG_pg b).2.2) (fun _ => polyGrowth_const _) hG_bd)
    rw [mixExpect_const (C := C) hp_sum] at h1
    calc φ * (cmixExpect p G).abs ≤ φ * (2 * s.abs / a) := mul_le_mul_of_nonneg_left h1 hφ.le
      _ ≤ φ * (2 * ((1 + Real.sqrt φ) / z.abs) / a) := by gcongr
      _ = (2 * (1 + Real.sqrt φ) / β) / z.abs := by dsimp only [a]; field_simp [hβ.ne', hφ.ne', hz_pos.ne']
  · have hE2_half : φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) ≤ 1 / 2 := by
      have hrew : mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) =
          mixExpect p (fun b g => (G b g).abs ^ 2) :=
        mixExpect_congr fun b g => by rw [hG_abs_tau b g, div_pow, Cx.abs_sq]
      rw [hrew]
      have hmono := mixExpect_mono hp (fun b => by simpa [sq] using polyGrowth_mul (hG_pg b).2.2 (hG_pg b).2.2)
        (fun _ => polyGrowth_const ((2 * s.abs / a) ^ 2)) fun b g =>
          pow_le_pow_left₀ (Cx.abs_nonneg _) (hG_bd b g) 2
      rw [mixExpect_const (C := C) hp_sum] at hmono
      have h2sa : 2 * s.abs / a ≤ (Real.sqrt (2 * φ))⁻¹ := by
        have h1 : 2 * (1 + Real.sqrt φ) * Real.sqrt (2 * φ) / a ≤ z.abs := by
          have hnum : 2 * (1 + Real.sqrt φ) * Real.sqrt (2 * φ) ≤ 2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) := by
            nlinarith [Real.sqrt_nonneg φ, Real.sqrt_nonneg (2 * φ)]
          exact (div_le_div_of_nonneg_right hnum ha.le).trans hR1_big
        have h2 : 2 * (1 + Real.sqrt φ) * Real.sqrt (2 * φ) ≤ z.abs * a := (div_le_iff₀ ha).mp h1
        have h3 : 2 * ((1 + Real.sqrt φ) / z.abs) / a ≤ (Real.sqrt (2 * φ))⁻¹ := by
          rw [← one_div, div_le_div_iff₀ ha (Real.sqrt_pos.mpr (by positivity))]
          have : 2 * ((1 + Real.sqrt φ) / z.abs) * Real.sqrt (2 * φ) =
              (2 * (1 + Real.sqrt φ) * Real.sqrt (2 * φ)) / z.abs := by ring
          rw [this, one_mul, div_le_iff₀ hz_pos]; linarith
        exact (div_le_div_of_nonneg_right (by linarith) ha.le).trans h3
      have hsq_bd : (2 * s.abs / a) ^ 2 ≤ (2 * φ)⁻¹ := by
        have h1 := pow_le_pow_left₀ (div_nonneg (mul_nonneg two_pos.le (Cx.abs_nonneg _)) ha.le) h2sa 2
        rwa [inv_pow, Real.sq_sqrt (by positivity)] at h1
      calc φ * mixExpect p (fun b g => (G b g).abs ^ 2) ≤ φ * (2 * s.abs / a) ^ 2 := mul_le_mul_of_nonneg_left hmono hφ.le
        _ ≤ φ * (2 * φ)⁻¹ := mul_le_mul_of_nonneg_left hsq_bd hφ.le
        _ = 1 / 2 := by field_simp [hφ.ne']
    have him := bulkPhi_im_eq p hW_cont hW0 hW1 hφ hβ z τ hτ.1
    rw [← hτ.2] at him
    have hτ_le : τ.im ≤ 2 * z.im := by
      have h1 := mul_le_mul_of_nonneg_left hE2_half hτ.1.le
      linarith
    have hs_im_eq : s.im = τ.im * s.normSq := by
      have hns : (-τ⁻¹).normSq = τ.normSq⁻¹ := by
        rw [← Cx.abs_sq, Cx.abs_neg, Cx.abs_inv, inv_pow, Cx.abs_sq]
      change (-(τ⁻¹)).im = τ.im * (-(τ⁻¹)).normSq
      rw [Cx.neg_im, Cx.inv_im, neg_div, neg_neg, hns, div_eq_mul_inv]
    have hs_ns : s.normSq ≤ (1 + Real.sqrt φ) ^ 2 / z.normSq := by
      rw [← Cx.abs_sq, ← Cx.abs_sq z, ← div_pow]
      exact pow_le_pow_left₀ (Cx.abs_nonneg _) hs_le 2
    rw [hs_im_eq]
    calc τ.im * s.normSq ≤ (2 * z.im) * ((1 + Real.sqrt φ) ^ 2 / z.normSq) :=
          mul_le_mul hτ_le hs_ns (Cx.normSq_nonneg _) (by positivity)
      _ = 2 * (1 + Real.sqrt φ) ^ 2 * z.im / z.normSq := by ring

/-! ### 7.3 Cauchy Representation, Helly Selection, and Existence/Uniqueness of the Effective Bulk Law -/

/-- For every Borel probability law `F` and `z ∈ ℂ⁺`, `Im S_F(z) > 0`. -/
lemma ProbLaw.stieltjes_im_pos (F : ProbLaw) {z : Cx} (hz : 0 < z.im) :
    0 < (F.stieltjes z).im := by
  rcases z with ⟨x, η⟩
  change 0 < impInt (fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im)
  have hη : 0 < η := hz
  have hker_eq : ∀ t : ℝ, ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im =
      2 * η * (t - x) / ((t - x) ^ 2 + η ^ 2) ^ 2 := fun t => (inv_sq_sub_re_im t x η).2
  let f : ℝ → ℝ := fun t => F.cdf t * ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im
  have hker_c : Continuous (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) := by
    have heq : (fun t : ℝ => ((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im) =
        fun t => 2 * η * (t - x) / ((t - x) ^ 2 + η ^ 2) ^ 2 := funext hker_eq
    rw [heq]
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2)
      fun t => ne_of_gt (by positivity)
  have htail_f : ∃ M ≥ 0, ∀ t : ℝ, 1 ≤ |t| → |f t| ≤ M / t ^ 2 := by
    set R₀ : ℝ := max 1 (2 * |x| + 1)
    refine ⟨max 4 (R₀ ^ 2 / η ^ 2), by positivity, fun t ht => ?_⟩
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (F.cdf_nonneg t)]
    have hker_bd : |((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im| ≤ ((t - x) ^ 2 + η ^ 2)⁻¹ := by
      have h1 := Cx.abs_im_le (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹)
      have h2 : (((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹).abs = ((t - x) ^ 2 + η ^ 2)⁻¹ := by
        rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq]; unfold Cx.normSq; simp
      rwa [h2] at h1
    have hf1 : F.cdf t * |((Cx.ofReal t - Cx.mk x η) ^ 2)⁻¹.im| ≤ ((t - x) ^ 2 + η ^ 2)⁻¹ :=
      (mul_le_mul (F.cdf_le_one t) hker_bd (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    by_cases hbig : R₀ ≤ |t|
    · have htx : |t| / 2 ≤ |t - x| := by
        have h1 : 2 * |x| + 1 ≤ |t| := (le_max_right 1 _).trans hbig
        have h2 := abs_sub_abs_le_abs_sub t x
        linarith
      have hsq : t ^ 2 / 4 ≤ (t - x) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) htx 2
        rw [div_pow, sq_abs, sq_abs] at h1; linarith
      have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
      have hinv : ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ 4 / t ^ 2 := by
        calc ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ (t ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (by linarith [sq_nonneg η])
          _ = 4 / t ^ 2 := by field_simp [ht2.ne']
      exact hf1.trans (hinv.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht2.le))
    · push_neg at hbig
      have ht2_le : t ^ 2 ≤ R₀ ^ 2 := by
        rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) hbig.le 2
      have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
      have hinv : ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ (R₀ ^ 2 / η ^ 2) / t ^ 2 := by
        calc ((t - x) ^ 2 + η ^ 2)⁻¹ ≤ (η ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith [sq_nonneg (t - x)])
          _ = (η ^ 2)⁻¹ * (t ^ 2 / t ^ 2) := by rw [div_self ht2.ne', mul_one]
          _ ≤ (η ^ 2)⁻¹ * (R₀ ^ 2 / t ^ 2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht2_le ht2.le) (by positivity)
          _ = (R₀ ^ 2 / η ^ 2) / t ^ 2 := by ring
      exact hf1.trans (hinv.trans (div_le_div_of_nonneg_right (le_max_right _ _) ht2.le))
  obtain ⟨Mf, hMf, hMf_bd⟩ := htail_f
  have hshift := impInt_add_const_of_tail (f := f) x hMf
    (fun a b hab => rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _) hker_c.continuousOn)
    (fun a c b hac hcb => rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (F.mono.monotoneOn _) hker_c.continuousOn)
    hMf_bd
  -- Pick U ≥ 1 with F(x + U) ≥ 3/4 and F(x - U) ≤ 1/4
  have htop := (Metric.tendsto_nhds.mp F.tendsto_top) (1 / 4 : ℝ) (by norm_num)
  have hbot := (Metric.tendsto_nhds.mp F.tendsto_bot) (1 / 4 : ℝ) (by norm_num)
  rw [Filter.eventually_atTop] at htop; rw [Filter.eventually_atBot] at hbot
  obtain ⟨A₁, hA₁⟩ := htop; obtain ⟨A₂, hA₂⟩ := hbot
  set U : ℝ := max 1 (max (A₁ - x) (x - A₂))
  have hU1 : 1 ≤ U := le_max_left _ _
  have hFU_hi : (3 / 4 : ℝ) ≤ F.cdf (x + U) := by
    have h1 := hA₁ (x + U) (by linarith [(le_max_left (A₁ - x) (x - A₂)).trans (le_max_right 1 _)])
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
  have hFU_lo : F.cdf (x - U) ≤ (1 / 4 : ℝ) := by
    have h1 := hA₂ (x - U) (by linarith [(le_max_right (A₁ - x) (x - A₂)).trans (le_max_right 1 _)])
    rw [Real.dist_eq, sub_zero] at h1; linarith [(abs_lt.mp h1).2]
  set c₀ : ℝ := η * U / ((U + 1) ^ 2 + η ^ 2) ^ 2
  have hc₀ : 0 < c₀ := by positivity
  -- Show for all R ≥ U + 1, c₀ ≤ rInt (-R) R (fun u => f (u + x))
  have hR_low : ∀ R : ℝ, U + 1 ≤ R → c₀ ≤ rInt (-R) R (fun u => f (u + x)) := by
    intro R hR
    let k : ℝ → ℝ := fun u => 2 * η * u / (u ^ 2 + η ^ 2) ^ 2
    have hkc : Continuous k :=
      (continuous_const.mul continuous_id).div (((continuous_pow 2).add continuous_const).pow 2)
        fun u => ne_of_gt (by positivity)
    have hfx_eq : ∀ u : ℝ, f (u + x) = F.cdf (x + u) * k u := fun u => by
      dsimp only [f, k]; rw [hker_eq (u + x)]
      have h1 : u + x = x + u := add_comm u x
      have h2 : x + u - x = u := by ring
      rw [h1, h2]
    have hFp_m : Monotone (fun u => F.cdf (x + u)) := fun u v huv => F.mono (by linarith)
    have hFm_m : Monotone (fun u => -(F.cdf (x - u))) := fun u v huv => neg_le_neg (F.mono (by linarith))
    have hsplit_0 : rInt (-R) 0 (fun u => F.cdf (x + u) * k u) + rInt 0 R (fun u => F.cdf (x + u) * k u) =
        rInt (-R) R (fun u => F.cdf (x + u) * k u) :=
      rInt_add_adjacent_of_mono_mul_continuousOn (by linarith) (by linarith) (hFp_m.monotoneOn _) hkc.continuousOn
    have hneg_part : HasRInt (fun u => (-F.cdf (x - u)) * k u) 0 R
        (rInt (-R) 0 (fun u => F.cdf (x + u) * k u)) := by
      have h_int := rIntegrable_mono_mul_continuousOn (by linarith : -R ≤ 0) (hFp_m.monotoneOn _) hkc.continuousOn
      have h1 := hasRInt_neg_arg (a := 0) (b := R) (by simpa using hasRInt_rInt h_int)
      refine hasRInt_congr (by linarith) (fun u _ => ?_) h1
      dsimp only [k]
      have hsub : x + -u = x - u := by ring
      rw [hsub, neg_sq]; ring
    have hcomb : HasRInt (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) 0 R
        (rInt (-R) R (fun u => f (u + x))) := by
      have hadd := hasRInt_add (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by linarith : (0 : ℝ) ≤ R)
        (hFp_m.monotoneOn _) hkc.continuousOn)) hneg_part
      have hcongr_R : rInt (-R) R (fun u => F.cdf (x + u) * k u) = rInt (-R) R (fun u => f (u + x)) :=
        (rInt_eq_of_hasRInt (hasRInt_congr (by linarith) (fun u _ => (hfx_eq u).symm)
          (hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by linarith : -R ≤ R) (hFp_m.monotoneOn _) hkc.continuousOn)))).symm
      rw [add_comm, hsplit_0, hcongr_R] at hadd
      exact hasRInt_congr (by linarith) (fun u _ => by ring) hadd
    -- Split [0, R] at U and U + 1
    have hint_diff : ∀ a b : ℝ, a ≤ b → RIntegrable (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) a b := fun a b hab => by
      have h1 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hab (hFp_m.monotoneOn _) hkc.continuousOn)
      have h2 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hab (hFm_m.monotoneOn _) hkc.continuousOn)
      exact ⟨_, hasRInt_congr hab (fun u _ => by ring) (hasRInt_add h1 h2)⟩
    have hadd_diff : ∀ a c b : ℝ, a ≤ c → c ≤ b →
        rInt a c (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) +
        rInt c b (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) =
        rInt a b (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) := fun a c b hac hcb => by
      have hsp : ∀ p q : ℝ, p ≤ q →
          rInt p q (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) =
          rInt p q (fun u => F.cdf (x + u) * k u) + rInt p q (fun u => (-F.cdf (x - u)) * k u) := fun p q hpq => by
        have h1 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hpq (hFp_m.monotoneOn _) hkc.continuousOn)
        have h2 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hpq (hFm_m.monotoneOn _) hkc.continuousOn)
        exact rInt_eq_of_hasRInt (hasRInt_congr hpq (fun u _ => by ring) (hasRInt_add h1 h2))
      rw [hsp a c hac, hsp c b hcb, hsp a b (hac.trans hcb)]
      have s1 := rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (hFp_m.monotoneOn _) hkc.continuousOn
      have s2 := rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (hFm_m.monotoneOn _) hkc.continuousOn
      linarith
    have hnn_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        0 ≤ rInt a b (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) := fun a b ha hab => by
      simpa using hasRInt_mono hab (hasRInt_const 0 a b) (hasRInt_rInt (hint_diff a b hab)) fun u hu =>
        mul_nonneg (sub_nonneg.mpr (F.mono (by linarith [hu.1])))
          (div_nonneg (by nlinarith [hu.1, hη]) (by positivity))
    have hmid_ge : c₀ ≤ rInt U (U + 1) (fun u => (F.cdf (x + u) - F.cdf (x - u)) * k u) := by
      have hconst := hasRInt_const c₀ U (U + 1)
      have hlen : c₀ * (U + 1 - U) = c₀ := by ring
      rw [hlen] at hconst
      refine hasRInt_mono (by linarith) hconst (hasRInt_rInt (hint_diff U (U + 1) (by linarith))) fun u hu => ?_
      have hFdiff : (1 / 2 : ℝ) ≤ F.cdf (x + u) - F.cdf (x - u) := by
        have h1 : F.cdf (x + U) ≤ F.cdf (x + u) := F.mono (by linarith [hu.1])
        have h2 : F.cdf (x - u) ≤ F.cdf (x - U) := F.mono (by linarith [hu.1])
        linarith
      have hk_ge : 2 * c₀ ≤ k u := by
        dsimp only [c₀, k]
        have hUpos : 0 < U := by linarith
        have hupos : 0 < u := by linarith [hu.1]
        have hnum : 2 * (η * U) ≤ 2 * η * u := by nlinarith [hu.1]
        have hden : (u ^ 2 + η ^ 2) ^ 2 ≤ ((U + 1) ^ 2 + η ^ 2) ^ 2 := by
          have h1 : u ^ 2 ≤ (U + 1) ^ 2 := by nlinarith [hu.1, hu.2]
          nlinarith [sq_nonneg u, sq_nonneg (U + 1), sq_nonneg η]
        have h1 : 2 * (η * U) / ((U + 1) ^ 2 + η ^ 2) ^ 2 ≤ 2 * η * u / (u ^ 2 + η ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        linarith [show 2 * (η * U / ((U + 1) ^ 2 + η ^ 2) ^ 2) = 2 * (η * U) / ((U + 1) ^ 2 + η ^ 2) ^ 2 by ring]
      calc c₀ = (1 / 2 : ℝ) * (2 * c₀) := by ring
        _ ≤ (F.cdf (x + u) - F.cdf (x - u)) * k u := mul_le_mul hFdiff hk_ge (by positivity) (by linarith)
    have hsp1 := hadd_diff 0 U (U + 1) (by linarith) (by linarith)
    have hsp2 := hadd_diff 0 (U + 1) R (by linarith) hR
    have heq := rInt_eq_of_hasRInt hcomb
    linarith [hnn_int 0 U le_rfl (by linarith), hnn_int (U + 1) R (by linarith) hR]
  have hle := le_of_tendsto_of_tendsto tendsto_const_nhds hshift.2 ((eventually_ge_atTop (U + 1)).mono hR_low)
  exact hc₀.trans_le hle

/-! #### Basic `HasCxDerivAt` combinators and asymptotic Cauchy-rectangle helpers -/

private lemma hasCxDerivAt_add {f g : Cx → Cx} {df dg z : Cx}
    (hf : HasCxDerivAt f df z) (hg : HasCxDerivAt g dg z) :
    HasCxDerivAt (fun w => f w + g w) (df + dg) z := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := hf (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := hg (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw => ?_⟩
  have heq : (f w + g w) - (f z + g z) - (df + dg) * (w - z) =
      (f w - f z - df * (w - z)) + (g w - g z - dg * (w - z)) := by ring
  rw [heq]
  have hb1 := h1 w (hw.trans_le (min_le_left _ _))
  have hb2 := h2 w (hw.trans_le (min_le_right _ _))
  linarith [Cx.abs_add_le (f w - f z - df * (w - z)) (g w - g z - dg * (w - z))]

private lemma hasCxDerivAt_const_mul (c : Cx) {f : Cx → Cx} {df z : Cx}
    (hf : HasCxDerivAt f df z) :
    HasCxDerivAt (fun w => c * f w) (c * df) z := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := hf (ε / (c.abs + 1)) (by positivity [Cx.abs_nonneg c])
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have heq : c * f w - c * f z - c * df * (w - z) = c * (f w - f z - df * (w - z)) := by ring
  rw [heq, Cx.abs_mul]
  have hb := h1 w hw
  have hle : c.abs * (ε / (c.abs + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity [Cx.abs_nonneg c])]
    nlinarith [Cx.abs_nonneg c]
  calc c.abs * (f w - f z - df * (w - z)).abs
      ≤ c.abs * (ε / (c.abs + 1) * (w - z).abs) := mul_le_mul_of_nonneg_left hb (Cx.abs_nonneg c)
    _ = (c.abs * (ε / (c.abs + 1))) * (w - z).abs := by ring
    _ ≤ ε * (w - z).abs := mul_le_mul_of_nonneg_right hle (Cx.abs_nonneg _)

private lemma hasCxDerivAt_sub {f g : Cx → Cx} {df dg z : Cx}
    (hf : HasCxDerivAt f df z) (hg : HasCxDerivAt g dg z) :
    HasCxDerivAt (fun w => f w - g w) (df - dg) z := by
  have h1 := hasCxDerivAt_add hf (hasCxDerivAt_const_mul (-1) hg)
  convert h1 using 1 <;> [ext w; skip] <;> ring

private lemma hasCxDerivAt_const (c z : Cx) : HasCxDerivAt (fun _ => c) 0 z := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun w _ => ?_⟩
  have h0 : c - c - 0 * (w - z) = 0 := by ring
  rw [h0, show (0 : Cx).abs = 0 by simp [Cx.abs, Cx.normSq]]
  exact mul_nonneg hε.le (Cx.abs_nonneg _)

private lemma hasCxDerivAt_shift {f : Cx → Cx} {df z c : Cx}
    (hf : HasCxDerivAt f df (z + c)) :
    HasCxDerivAt (fun w => f (w + c)) df z := by
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := hf ε hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  have heq : (w + c) - (z + c) = w - z := by ring
  have h2 := h1 (w + c) (by rwa [heq])
  rwa [heq] at h2

private lemma hasCxDerivAt_inv_sub {a z : Cx} (hne : z - a ≠ 0) :
    HasCxDerivAt (fun w => (w - a)⁻¹) (-((z - a) ^ 2)⁻¹) z := by
  intro ε hε
  set d₀ : ℝ := (z - a).abs
  have hd₀ : 0 < d₀ := Cx.abs_pos hne
  refine ⟨min (d₀ / 2) (ε * d₀ ^ 3 / 2), lt_min (by positivity) (by positivity), fun w hw => ?_⟩
  have hge : d₀ / 2 ≤ (w - a).abs := by
    have h1 := Cx.abs_sub_abs_le (z - a) (w - a)
    have hrew : (z - a) - (w - a) = -(w - z) := by ring
    rw [hrew, Cx.abs_neg] at h1
    linarith [hw.trans_le (min_le_left _ _)]
  have hwnz : w - a ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
  have hdiff : (w - a)⁻¹ - (z - a)⁻¹ - -((z - a) ^ 2)⁻¹ * (w - z) =
      (w - z) ^ 2 / ((w - a) * (z - a) ^ 2) := by
    field_simp [hne, hwnz]; ring
  rw [hdiff, Cx.abs_div, sq, Cx.abs_mul, Cx.abs_mul, sq, Cx.abs_mul]
  have hden : d₀ ^ 3 / 2 ≤ (w - a).abs * (d₀ * d₀) := by
    linarith [mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ d₀ * d₀)]
  have hlt2 : (w - z).abs < ε * d₀ ^ 3 / 2 := hw.trans_le (min_le_right _ _)
  have hwnn : 0 ≤ (w - z).abs := Cx.abs_nonneg _
  calc (w - z).abs * (w - z).abs / ((w - a).abs * (d₀ * d₀))
      ≤ (w - z).abs * (w - z).abs / (d₀ ^ 3 / 2) :=
        div_le_div_of_nonneg_left (mul_nonneg hwnn hwnn) (by positivity) hden
    _ ≤ (ε * d₀ ^ 3 / 2) * (w - z).abs / (d₀ ^ 3 / 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlt2.le hwnn) (by positivity)
    _ = ε * (w - z).abs := by field_simp [show d₀ ^ 3 / 2 ≠ 0 by positivity]

private lemma hasCxDerivAt_div_sub {f : Cx → Cx} {df a z : Cx}
    (hf : HasCxDerivAt f df z) (hne : z - a ≠ 0) :
    HasCxDerivAt (fun w => f w / (w - a)) ((df * (z - a) - f z) / (z - a) ^ 2) z := by
  intro ε hε
  set d₀ : ℝ := (z - a).abs
  have hd₀ : 0 < d₀ := Cx.abs_pos hne
  obtain ⟨δ₁, hδ₁, h1⟩ := hf (ε * d₀ / 6) (by positivity)
  set C₁ : ℝ := 2 * (df.abs * d₀ + (f z).abs) / d₀ ^ 3 + 2 * (ε * d₀ / 6) / d₀ ^ 2 + 1
  have hC₁ : 0 < C₁ := by positivity [Cx.abs_nonneg df, Cx.abs_nonneg (f z)]
  refine ⟨min δ₁ (min (d₀ / 2) (ε / (3 * C₁))), lt_min hδ₁ (lt_min (by positivity) (by positivity)), fun w hw => ?_⟩
  have hge : d₀ / 2 ≤ (w - a).abs := by
    have hsub := Cx.abs_sub_abs_le (z - a) (w - a)
    have hrew : (z - a) - (w - a) = -(w - z) := by ring
    rw [hrew, Cx.abs_neg] at hsub
    linarith [hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))]
  have hwnz : w - a ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
  have hrem : f w / (w - a) - f z / (z - a) - ((df * (z - a) - f z) / (z - a) ^ 2) * (w - z) =
      (f w - f z - df * (w - z)) / (w - a) +
      (w - z) * (w - z) * (f z - df * (z - a)) / ((w - a) * (z - a) ^ 2) := by
    field_simp [hne, hwnz]; ring
  rw [hrem]
  have htri := Cx.abs_add_le ((f w - f z - df * (w - z)) / (w - a))
    ((w - z) * (w - z) * (f z - df * (z - a)) / ((w - a) * (z - a) ^ 2))
  have ht1 : ((f w - f z - df * (w - z)) / (w - a)).abs ≤ (ε / 3) * (w - z).abs := by
    rw [Cx.abs_div]
    have hb1 := h1 w (hw.trans_le (min_le_left _ _))
    calc (f w - f z - df * (w - z)).abs / (w - a).abs
        ≤ (ε * d₀ / 6 * (w - z).abs) / (d₀ / 2) := div_le_div₀ (by positivity [Cx.abs_nonneg (w - z)]) hb1 (by positivity) hge
      _ = (ε / 3) * (w - z).abs := by field_simp [hd₀.ne']; ring
  have ht2 : ((w - z) * (w - z) * (f z - df * (z - a)) / ((w - a) * (z - a) ^ 2)).abs ≤ (ε / 3) * (w - z).abs := by
    rw [Cx.abs_div, Cx.abs_mul, Cx.abs_mul, Cx.abs_mul, sq, Cx.abs_mul]
    have hnum_c : (f z - df * (z - a)).abs ≤ df.abs * d₀ + (f z).abs := by
      have h := Cx.abs_add_le (f z) (-(df * (z - a)))
      rw [← sub_eq_add_neg, Cx.abs_neg, Cx.abs_mul] at h; linarith
    have hden : d₀ ^ 3 / 2 ≤ (w - a).abs * (d₀ * d₀) := by
      linarith [mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ d₀ * d₀)]
    have hlt_w : (w - z).abs < ε / (3 * C₁) := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hcoef : 2 * (df.abs * d₀ + (f z).abs) / d₀ ^ 3 ≤ C₁ := by
      dsimp only [C₁]; linarith [show 0 ≤ 2 * (ε * d₀ / 6) / d₀ ^ 2 by positivity]
    have hwnn : 0 ≤ (w - z).abs := Cx.abs_nonneg _
    have hnum : (w - z).abs * (w - z).abs * (f z - df * (z - a)).abs ≤
        (w - z).abs * (w - z).abs * (df.abs * d₀ + (f z).abs) :=
      mul_le_mul_of_nonneg_left hnum_c (mul_nonneg hwnn hwnn)
    calc (w - z).abs * (w - z).abs * (f z - df * (z - a)).abs / ((w - a).abs * (d₀ * d₀))
        ≤ (w - z).abs * (w - z).abs * (df.abs * d₀ + (f z).abs) / (d₀ ^ 3 / 2) :=
          div_le_div₀ (by positivity [Cx.abs_nonneg df, Cx.abs_nonneg (f z)]) hnum (by positivity) hden
      _ = (2 * (df.abs * d₀ + (f z).abs) / d₀ ^ 3) * (w - z).abs * (w - z).abs := by field_simp [hd₀.ne']
      _ ≤ C₁ * (ε / (3 * C₁)) * (w - z).abs :=
          mul_le_mul_of_nonneg_right (mul_le_mul hcoef hlt_w.le hwnn hC₁.le) hwnn
      _ = (ε / 3) * (w - z).abs := by field_simp [hC₁.ne']
  nlinarith [Cx.abs_nonneg (w - z)]

/-- Cauchy-kernel improper integral `∫_{-∞}^∞ η / ((t - x₀)^2 + η^2) dt = cauchyConst` for `η > 0`. -/
private lemma hasImpInt_cauchy_kernel (x₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    HasImpInt (fun t : ℝ => η / ((t - x₀) ^ 2 + η ^ 2)) cauchyConst := by
  have hscale : HasImpInt (fun u : ℝ => η / (u ^ 2 + η ^ 2)) cauchyConst := by
    have h1 := hasImpInt_const_mul η⁻¹ (hasImpInt_const_mul_arg (inv_ne_zero hη.ne') hasImpInt_inv_one_add_sq)
    have hval : η⁻¹ * (|η⁻¹|⁻¹ * cauchyConst) = cauchyConst := by
      rw [abs_inv, abs_of_pos hη, inv_inv, ← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
    rw [hval] at h1
    refine hasImpInt_congr (fun u => ?_) h1
    field_simp [hη.ne']; ring
  have hc : Continuous (fun u : ℝ => η / (u ^ 2 + η ^ 2)) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) fun u => ne_of_gt (by positivity)
  have htail : ∀ u : ℝ, 1 ≤ |u| → |η / (u ^ 2 + η ^ 2)| ≤ η / u ^ 2 := fun u hu => by
    rw [abs_of_pos (by positivity)]
    have hu2 : 0 < u ^ 2 := by rw [← sq_abs]; positivity
    exact div_le_div_of_nonneg_left hη.le hu2 (by linarith [sq_nonneg η])
  have hsh := impInt_add_const_of_continuous_tail (-x₀) hη.le hc htail
  rw [impInt_eq_of_hasImpInt hscale] at hsh
  exact hasImpInt_congr (fun t => by simp [sub_eq_add_neg]) hsh

/-- General improper-integral & tail properties of `impIntIic x g` for continuous `g` with `M / t²` tail. -/
private lemma impIntIic_props_of_continuous_tail {g : ℝ → ℝ} {R₀ M : ℝ}
    (hg : Continuous g) (hR₀ : 1 ≤ R₀) (hM : 0 ≤ M)
    (htail : ∀ t : ℝ, R₀ ≤ |t| → |g t| ≤ M / t ^ 2) :
    ImpIntegrable g ∧
    (∀ x : ℝ, ImpIntegrableIic x g) ∧
    (∀ x y : ℝ, x ≤ y → impIntIic y g - impIntIic x g = rInt x y g) ∧
    (∀ x : ℝ, HasDerivAt (fun u => impIntIic u g) (g x) x) ∧
    (∀ x : ℝ, x ≤ -R₀ → |impIntIic x g| ≤ M / (-x)) ∧
    (∀ x : ℝ, R₀ ≤ x → |impInt g - impIntIic x g| ≤ M / x) := by
  have hg_int : ∀ a b : ℝ, a ≤ b → RIntegrable g a b := fun a b hab =>
    rIntegrable_of_continuousOn hab hg.continuousOn
  have hg_add : ∀ a c b : ℝ, a ≤ c → c ≤ b → rInt a c g + rInt c b g = rInt a b g := fun a c b hac hcb =>
    rInt_add_adjacent_of_continuousOn hac hcb hg.continuousOn
  -- Bound |g| ≤ B₀ on [-R₀, R₀] so |g t| ≤ M₀ / t^2 for all |t| ≥ 1
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Set.Icc (-R₀) R₀))
  set M₀ : ℝ := max M (max B₀ 0 * R₀ ^ 2)
  have hM₀ : 0 ≤ M₀ := le_trans hM (le_max_left _ _)
  have htail1 : ∀ t : ℝ, 1 ≤ |t| → |g t| ≤ M₀ / t ^ 2 := fun t ht => by
    have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
    by_cases hbig : R₀ ≤ |t|
    · exact (htail t hbig).trans (div_le_div_of_nonneg_right (le_max_left _ _) ht2.le)
    · push_neg at hbig
      have ht_mem : t ∈ Set.Icc (-R₀) R₀ := abs_le.mp hbig.le
      have hgt : |g t| ≤ max B₀ 0 := (by simpa [Real.norm_eq_abs] using hB₀ t ht_mem : |g t| ≤ B₀).trans (le_max_left _ _)
      have htsq : t ^ 2 ≤ R₀ ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) hbig.le 2
      have h1 : |g t| ≤ (max B₀ 0 * R₀ ^ 2) / t ^ 2 := by
        rw [le_div_iff₀ ht2]; nlinarith [le_max_right B₀ 0]
      exact h1.trans (div_le_div_of_nonneg_right (le_max_right _ _) ht2.le)
  have hg_imp : ImpIntegrable g := (impIntegrable_of_continuous_tail hM₀ hg htail1).1
  -- ImpIntegrableIic x g for every x
  have hiic : ∀ x : ℝ, ImpIntegrableIic x g := fun x => by
    set A : ℝ := max R₀ (2 * |x| + 1)
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Set.Icc (-A) (max x A)))
    set Mx : ℝ := max (9 * M / 4) (max B₁ 0 * (|x| + A) ^ 2)
    have hMx : 0 ≤ Mx := le_trans (by positivity) (le_max_left _ _)
    refine (hasImpIntIic_of_tail_inv_sq (B := x) (M := Mx) hMx
      (fun a b hab _ => hg_int a b hab) (fun a c b hac hcb _ => hg_add a c b hac hcb) fun t ht => ?_).1
    have hxt_pos : 0 < x - t := by linarith
    by_cases hbig : t ≤ -A
    · have ht_abs : A ≤ |t| := by rw [abs_of_neg (by linarith [le_max_left R₀ (2 * |x| + 1)])]; linarith
      have htR₀ : R₀ ≤ |t| := (le_max_left _ _).trans ht_abs
      have hxt_le : x - t ≤ (3 / 2 : ℝ) * |t| := by
        have h2x : 2 * |x| + 1 ≤ |t| := (le_max_right _ _).trans ht_abs
        have habs_t : -t = |t| := by rw [abs_of_neg (by linarith [le_max_left R₀ (2 * |x| + 1)])]
        linarith [le_abs_self x]
      have hsq : (x - t) ^ 2 ≤ (9 / 4 : ℝ) * t ^ 2 := by
        have h1 := pow_le_pow_left₀ hxt_pos.le hxt_le 2
        rw [mul_pow, sq_abs] at h1; linarith
      have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; nlinarith [htR₀, hR₀]
      have h1 : M / t ^ 2 ≤ (9 * M / 4) / (x - t) ^ 2 := by
        rw [div_le_div_iff₀ ht2 (sq_pos_of_pos hxt_pos)]; nlinarith
      exact (htail t htR₀).trans (h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    · push_neg at hbig
      have ht_mem : t ∈ Set.Icc (-A) (max x A) := ⟨hbig.le, (by linarith : t ≤ x).trans (le_max_left _ _)⟩
      have hgt : |g t| ≤ max B₁ 0 := (by simpa [Real.norm_eq_abs] using hB₁ t ht_mem : |g t| ≤ B₁).trans (le_max_left _ _)
      have hxt_le : x - t ≤ |x| + A := by linarith [le_abs_self x]
      have hsq : (x - t) ^ 2 ≤ (|x| + A) ^ 2 := pow_le_pow_left₀ hxt_pos.le hxt_le 2
      have h1 : |g t| ≤ (max B₁ 0 * (|x| + A) ^ 2) / (x - t) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hxt_pos)]; nlinarith [le_max_right B₁ 0]
      exact h1.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  -- Difference identity: impIntIic y g - impIntIic x g = rInt x y g
  have hdiff : ∀ x y : ℝ, x ≤ y → impIntIic y g - impIntIic x g = rInt x y g := fun x y hxy => by
    have hx := hasImpIntIic_impIntIic (hiic x)
    have hy := hasImpIntIic_impIntIic (hiic y)
    have hshift : Tendsto (fun R : ℝ => rInt (x - (R - (y - x))) x g + rInt x y g) atTop
        (𝓝 (impIntIic x g + rInt x y g)) := by
      have harg : Tendsto (fun R : ℝ => R - (y - x)) atTop atTop := by
        have hrew : (fun R : ℝ => R - (y - x)) = fun R => R + (-(y - x)) := by ext R; ring
        rw [hrew]; exact tendsto_id.atTop_add tendsto_const_nhds
      exact (hx.2.comp harg).add tendsto_const_nhds
    have hcongr : Tendsto (fun R : ℝ => rInt (y - R) y g) atTop (𝓝 (impIntIic x g + rInt x y g)) := by
      refine hshift.congr' ?_
      filter_upwards [eventually_ge_atTop (y - x)] with R hR
      have hrew : x - (R - (y - x)) = y - R := by ring
      rw [hrew]
      exact hg_add (y - R) x y (by linarith) hxy
    linarith [tendsto_nhds_unique hy.2 hcongr]
  -- Derivative: HasDerivAt (fun u => impIntIic u g) (g x) x
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u => impIntIic u g) (g x) x := fun x => by
    rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := (Metric.continuousAt_iff.mp hg.continuousAt) (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun u hu => ?_⟩
    rw [Real.dist_eq] at hu ⊢; rw [sub_zero]
    by_cases hux : u = x
    · subst hux; simpa using hε
    have hbd_seg : |impIntIic u g - impIntIic x g - (u - x) * g x| ≤ (ε / 2) * |u - x| := by
      rcases le_total x u with hxu | hux_le
      · rw [hdiff x u hxu, abs_of_nonneg (sub_nonneg.mpr hxu)]
        have hsub := hasRInt_sub (hasRInt_rInt (hg_int x u hxu)) (hasRInt_const (g x) x u)
        rw [mul_comm (g x)] at hsub
        exact abs_hasRInt_le_const hxu hsub fun t ht => by
          have htx : |t - x| < δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
            exact (sub_le_sub_right ht.2 x).trans_lt (by rwa [abs_of_nonneg (sub_nonneg.mpr hxu)] at hu)
          exact (by simpa [Real.dist_eq] using hδ_prop htx : |g t - g x| < ε / 2).le
      · have heq : impIntIic u g - impIntIic x g - (u - x) * g x =
            -(rInt u x g - (x - u) * g x) := by linarith [hdiff u x hux_le]
        rw [heq, abs_neg, abs_sub_comm u x, abs_of_nonneg (sub_nonneg.mpr hux_le)]
        have hsub := hasRInt_sub (hasRInt_rInt (hg_int u x hux_le)) (hasRInt_const (g x) u x)
        rw [mul_comm (g x)] at hsub
        exact abs_hasRInt_le_const hux_le hsub fun t ht => by
          have htx : |t - x| < δ := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
            exact (sub_le_sub_left ht.1 x).trans_lt (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hux_le)] at hu)
          exact (by simpa [Real.dist_eq] using hδ_prop htx : |g t - g x| < ε / 2).le
    rw [abs_of_nonneg (by positivity)]
    simp only [smul_eq_mul, Real.norm_eq_abs]
    have hne : |u - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hux)
    calc |u - x|⁻¹ * |impIntIic u g - impIntIic x g - (u - x) * g x|
        ≤ |u - x|⁻¹ * ((ε / 2) * |u - x|) := mul_le_mul_of_nonneg_left hbd_seg (by positivity)
      _ = ε / 2 := by field_simp [hne]
      _ < ε := by linarith
  -- Left tail: x ≤ -R₀ → |impIntIic x g| ≤ M / (-x)
  have hleft_tail : ∀ x : ℝ, x ≤ -R₀ → |impIntIic x g| ≤ M / (-x) := fun x hx => by
    have hmx_pos : 0 < -x := by linarith
    have hR_bd : ∀ R : ℝ, 0 < R → |rInt (x - R) x g| ≤ M / (-x) := fun R hR => by
      have h0 : HasRInt g (-(R - x)) (-(-x)) (rInt (x - R) x g) := by
        have h1 : -(R - x) = x - R := by ring
        have h2 : -(-x) = x := neg_neg x
        rw [h1, h2]; exact hasRInt_rInt (hg_int (x - R) x (by linarith))
      have hneg := hasRInt_neg_arg h0
      have hinv := hasRInt_const_mul M (hasRInt_inv_sq hmx_pos (by linarith : -x ≤ R - x))
      have habs := abs_hasRInt_le_of_le (by linarith) hneg hinv fun u hu => by
        have huR₀ : R₀ ≤ |-u| := by rw [abs_neg, abs_of_pos (by linarith [hu.1])]; linarith [hu.1]
        have hsq : (-u) ^ 2 = u ^ 2 := neg_sq u
        simpa [div_eq_mul_inv, hsq] using htail (-u) huR₀
      have hsub : M * ((-x)⁻¹ - (R - x)⁻¹) ≤ M / (-x) := by
        rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (show 0 < R - x by linarith)]
      exact habs.trans hsub
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hasImpIntIic_impIntIic (hiic x)).2)
      ((eventually_gt_atTop (0 : ℝ)).mono hR_bd)
  -- Right tail: R₀ ≤ x → |impInt g - impIntIic x g| ≤ M / x
  have hright_tail : ∀ x : ℝ, R₀ ≤ x → |impInt g - impIntIic x g| ≤ M / x := fun x hx => by
    have hx_pos : 0 < x := by linarith
    have hR_bd : ∀ R : ℝ, x ≤ R → |rInt (-R) R g - rInt (x - (x + R)) x g| ≤ M / x := fun R hR => by
      have hrew : x - (x + R) = -R := by ring
      rw [hrew]
      have hsp := hg_add (-R) x R (by linarith) hR
      have heq : rInt (-R) R g - rInt (-R) x g = rInt x R g := by linarith
      rw [heq]
      have hinv := hasRInt_const_mul M (hasRInt_inv_sq hx_pos hR)
      have habs := abs_hasRInt_le_of_le hR (hasRInt_rInt (hg_int x R hR)) hinv fun u hu => by
        have huR₀ : R₀ ≤ |u| := by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.1]
        simpa [div_eq_mul_inv] using htail u huR₀
      have hsub : M * (x⁻¹ - R⁻¹) ≤ M / x := by
        rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (show 0 < R by linarith)]
      exact habs.trans hsub
    have harg : Tendsto (fun R : ℝ => x + R) atTop atTop :=
      (tendsto_const_nhds (x := x)).add_atTop tendsto_id
    have ht := continuous_abs.continuousAt.tendsto.comp
      ((hasImpInt_impInt hg_imp).2.sub ((hasImpIntIic_impIntIic (hiic x)).2.comp harg))
    exact le_of_tendsto ht ((eventually_ge_atTop x).mono hR_bd)
  exact ⟨hg_imp, hiic, hdiff, hderiv, hleft_tail, hright_tail⟩

/-- Asymptotic Cauchy rectangle: if `H` is `C¹` on `{Im w ≥ 0}` and `|H w| ≤ C_bd / R²` on the 3 outer
edges of `[-R, R] × [0, R]` for large `R`, then `cRInt (-R) R (H ⟨t, 0⟩) → 0`. -/
private lemma cauchy_rect_bottom_tendsto_zero {H H' : Cx → Cx} {R_min C_bd : ℝ}
    (_hC : 0 ≤ C_bd)
    (hHre : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).re) {p | 0 ≤ p.2})
    (hHim : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).im) {p | 0 ≤ p.2})
    (hH're : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).re) {p | 0 ≤ p.2})
    (hH'im : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).im) {p | 0 ≤ p.2})
    (hderiv : ∀ x y : ℝ, 0 ≤ y → HasCxDerivAt H (H' ⟨x, y⟩) ⟨x, y⟩)
    (houter : ∀ R : ℝ, max 1 R_min ≤ R →
      (∀ x ∈ Set.Icc (-R) R, (H ⟨x, R⟩).abs ≤ C_bd / R ^ 2) ∧
      (∀ y ∈ Set.Icc 0 R, (H ⟨R, y⟩).abs ≤ C_bd / R ^ 2) ∧
      (∀ y ∈ Set.Icc 0 R, (H ⟨-R, y⟩).abs ≤ C_bd / R ^ 2)) :
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).re) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).im) atTop (𝓝 0) := by
  have habs_bd : ∀ R : ℝ, max 1 R_min ≤ R →
      (cRInt (-R) R (fun t => H ⟨t, 0⟩)).abs ≤ 4 * C_bd / R := by
    intro R hR
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hsub : Set.Icc (-R) R ×ˢ Set.Icc 0 R ⊆ {p : ℝ × ℝ | 0 ≤ p.2} := fun p hp => hp.2.1
    have hrect := cauchy_rect_eq_zero (by linarith : -R ≤ R) (by linarith : (0 : ℝ) ≤ R)
      (hHre.mono hsub) (hHim.mono hsub) (hH're.mono hsub) (hH'im.mono hsub)
      fun x _ y hy => hderiv x y hy.1
    have hbot_eq : cRInt (-R) R (fun t => H ⟨t, 0⟩) =
        cRInt (-R) R (fun x => H ⟨x, R⟩) - Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩) +
        Cx.I * cRInt 0 R (fun y => H ⟨-R, y⟩) := by linear_combination hrect
    obtain ⟨htop, hright, hleft⟩ := houter R hR
    have hb_top : (cRInt (-R) R (fun x => H ⟨x, R⟩)).abs ≤ (C_bd / R ^ 2) * (2 * R) := by
      have h := abs_cRInt_le_const (by linarith : -R ≤ R)
        (rIntegrable_of_continuousOn (by linarith) (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x _ => by simp; linarith))
        (rIntegrable_of_continuousOn (by linarith) (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x _ => by simp; linarith))
        htop
      rwa [show R - -R = 2 * R by ring] at h
    have hb_right : (cRInt 0 R (fun y => H ⟨R, y⟩)).abs ≤ (C_bd / R ^ 2) * R := by
      have h := abs_cRInt_le_const (by linarith : (0 : ℝ) ≤ R)
        (rIntegrable_of_continuousOn (by linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        (rIntegrable_of_continuousOn (by linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        hright
      rwa [sub_zero] at h
    have hb_left : (cRInt 0 R (fun y => H ⟨-R, y⟩)).abs ≤ (C_bd / R ^ 2) * R := by
      have h := abs_cRInt_le_const (by linarith : (0 : ℝ) ≤ R)
        (rIntegrable_of_continuousOn (by linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        (rIntegrable_of_continuousOn (by linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        hleft
      rwa [sub_zero] at h
    have hI : Cx.I.abs = 1 := by simp [Cx.abs, Cx.normSq]
    rw [hbot_eq]
    have h1 := Cx.abs_add_le (cRInt (-R) R (fun x => H ⟨x, R⟩) - Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩))
      (Cx.I * cRInt 0 R (fun y => H ⟨-R, y⟩))
    have h2 := Cx.abs_add_le (cRInt (-R) R (fun x => H ⟨x, R⟩)) (-(Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩)))
    rw [← sub_eq_add_neg, Cx.abs_neg, Cx.abs_mul, hI, one_mul] at h2
    rw [Cx.abs_mul, hI, one_mul] at h1
    have hsum : (C_bd / R ^ 2) * (2 * R) + (C_bd / R ^ 2) * R + (C_bd / R ^ 2) * R = 4 * C_bd / R := by
      field_simp [show R ≠ 0 by linarith]; ring
    linarith
  have hdom : Tendsto (fun R : ℝ => (4 * C_bd) * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4 * C_bd)
  constructor
  · refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max 1 R_min)] with R hR
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using (Cx.abs_re_le _).trans (habs_bd R hR)
  · refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max 1 R_min)] with R hR
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using (Cx.abs_im_le _).trans (habs_bd R hR)

/-- Asymptotic Cauchy rectangle with one removable interior singularity `(x₀, y₀)` (`y₀ > 0`). -/
private lemma cauchy_rect_bottom_tendsto_zero_off_point {H H' : Cx → Cx} {x₀ y₀ R_min C_bd : ℝ}
    (hy₀ : 0 < y₀) (_hC : 0 ≤ C_bd)
    (hHre : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).re) {p | 0 ≤ p.2})
    (hHim : ContinuousOn (fun p : ℝ × ℝ => (H ⟨p.1, p.2⟩).im) {p | 0 ≤ p.2})
    (hH're : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).re) ({p | 0 ≤ p.2} \ {(x₀, y₀)}))
    (hH'im : ContinuousOn (fun p : ℝ × ℝ => (H' ⟨p.1, p.2⟩).im) ({p | 0 ≤ p.2} \ {(x₀, y₀)}))
    (hderiv : ∀ x y : ℝ, 0 ≤ y → (x, y) ≠ (x₀, y₀) → HasCxDerivAt H (H' ⟨x, y⟩) ⟨x, y⟩)
    (houter : ∀ R : ℝ, max (max 1 R_min) (max (|x₀| + 1) (y₀ + 1)) ≤ R →
      (∀ x ∈ Set.Icc (-R) R, (H ⟨x, R⟩).abs ≤ C_bd / R ^ 2) ∧
      (∀ y ∈ Set.Icc 0 R, (H ⟨R, y⟩).abs ≤ C_bd / R ^ 2) ∧
      (∀ y ∈ Set.Icc 0 R, (H ⟨-R, y⟩).abs ≤ C_bd / R ^ 2)) :
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).re) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).im) atTop (𝓝 0) := by
  set R_thr : ℝ := max (max 1 R_min) (max (|x₀| + 1) (y₀ + 1))
  have habs_bd : ∀ R : ℝ, R_thr ≤ R →
      (cRInt (-R) R (fun t => H ⟨t, 0⟩)).abs ≤ 4 * C_bd / R := by
    intro R hR
    have hR1 : 1 ≤ R := ((le_max_left 1 R_min).trans (le_max_left _ _)).trans hR
    have hxR : |x₀| + 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
    have hyR : y₀ + 1 ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
    have hx₀_mem : x₀ ∈ Set.Ioo (-R) R := ⟨by linarith [neg_abs_le x₀], by linarith [le_abs_self x₀]⟩
    have hy₀_mem : y₀ ∈ Set.Ioo (0 : ℝ) R := ⟨hy₀, by linarith⟩
    have hsub : Set.Icc (-R) R ×ˢ Set.Icc 0 R ⊆ {p : ℝ × ℝ | 0 ≤ p.2} := fun p hp => hp.2.1
    have hsub' : (Set.Icc (-R) R ×ˢ Set.Icc 0 R) \ {(x₀, y₀)} ⊆ {p : ℝ × ℝ | 0 ≤ p.2} \ {(x₀, y₀)} :=
      Set.diff_subset_diff_left hsub
    have hrect := cauchy_rect_eq_zero_off_point hx₀_mem hy₀_mem
      (hHre.mono hsub) (hHim.mono hsub) (hH're.mono hsub') (hH'im.mono hsub')
      fun x _ y hy hne => hderiv x y hy.1 hne
    have hbot_eq : cRInt (-R) R (fun t => H ⟨t, 0⟩) =
        cRInt (-R) R (fun x => H ⟨x, R⟩) - Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩) +
        Cx.I * cRInt 0 R (fun y => H ⟨-R, y⟩) := by linear_combination hrect
    obtain ⟨htop, hright, hleft⟩ := houter R hR
    have hb_top : (cRInt (-R) R (fun x => H ⟨x, R⟩)).abs ≤ (C_bd / R ^ 2) * (2 * R) := by
      have h := abs_cRInt_le_const (by linarith : -R ≤ R)
        (rIntegrable_of_continuousOn (by linarith) (hHre.comp (continuousOn_id.prodMk continuousOn_const) fun x _ => by simp; linarith))
        (rIntegrable_of_continuousOn (by linarith) (hHim.comp (continuousOn_id.prodMk continuousOn_const) fun x _ => by simp; linarith))
        htop
      rwa [show R - -R = 2 * R by ring] at h
    have hb_right : (cRInt 0 R (fun y => H ⟨R, y⟩)).abs ≤ (C_bd / R ^ 2) * R := by
      have h := abs_cRInt_le_const (by linarith : (0 : ℝ) ≤ R)
        (rIntegrable_of_continuousOn (by linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        (rIntegrable_of_continuousOn (by linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        hright
      rwa [sub_zero] at h
    have hb_left : (cRInt 0 R (fun y => H ⟨-R, y⟩)).abs ≤ (C_bd / R ^ 2) * R := by
      have h := abs_cRInt_le_const (by linarith : (0 : ℝ) ≤ R)
        (rIntegrable_of_continuousOn (by linarith) (hHre.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        (rIntegrable_of_continuousOn (by linarith) (hHim.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => hy.1))
        hleft
      rwa [sub_zero] at h
    have hI : Cx.I.abs = 1 := by simp [Cx.abs, Cx.normSq]
    rw [hbot_eq]
    have h1 := Cx.abs_add_le (cRInt (-R) R (fun x => H ⟨x, R⟩) - Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩))
      (Cx.I * cRInt 0 R (fun y => H ⟨-R, y⟩))
    have h2 := Cx.abs_add_le (cRInt (-R) R (fun x => H ⟨x, R⟩)) (-(Cx.I * cRInt 0 R (fun y => H ⟨R, y⟩)))
    rw [← sub_eq_add_neg, Cx.abs_neg, Cx.abs_mul, hI, one_mul] at h2
    rw [Cx.abs_mul, hI, one_mul] at h1
    have hsum : (C_bd / R ^ 2) * (2 * R) + (C_bd / R ^ 2) * R + (C_bd / R ^ 2) * R = 4 * C_bd / R := by
      field_simp [show R ≠ 0 by linarith]; ring
    linarith
  have hdom : Tendsto (fun R : ℝ => (4 * C_bd) * R⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4 * C_bd)
  constructor
  · refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop R_thr] with R hR
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using (Cx.abs_re_le _).trans (habs_bd R hR)
  · refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop R_thr] with R hR
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using (Cx.abs_im_le _).trans (habs_bd R hR)

/-! #### Rectangle 1: Regularized density `Im bulkS(t + iη) / cauchyConst` has total mass `1` and uniform `O(η/R)` tails -/

private lemma continuousOn_comp_shift_snd {f : ℝ × ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : ContinuousOn f {q | 0 < q.2}) :
    ContinuousOn (fun q : ℝ × ℝ => f (q.1, q.2 + η)) {q | 0 ≤ q.2} :=
  hf.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
    fun q hq => by simp only [Set.mem_setOf_eq] at hq ⊢; linarith

private lemma continuous_slice_snd {f : ℝ × ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hf : ContinuousOn f {q | 0 < q.2}) :
    Continuous (fun t : ℝ => f (t, η)) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hf.continuousAt (IsOpen.mem_nhds (isOpen_lt continuous_const continuous_snd) hη)).comp
    (continuous_id.prodMk continuous_const).continuousAt

private lemma continuousOn_slice_zero {f : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f {q | 0 ≤ q.2}) :
    ContinuousOn (fun t : ℝ => f (t, 0)) (Set.Icc a b) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => show (0 : ℝ) ≤ 0 from le_rfl

private lemma bulkS_im_total_mass {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) :
    let R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
    let M_im : ℝ := 2 * (1 + Real.sqrt φ) ^ 2 * η
    HasImpInt (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) cauchyConst ∧
    (∀ x : ℝ, ImpIntegrableIic x (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im)) ∧
    (∀ x y : ℝ, x ≤ y →
      impIntIic y (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) -
      impIntIic x (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) =
      rInt x y (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im)) ∧
    (∀ x : ℝ, HasDerivAt (fun u => impIntIic u (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im))
      (bulkS p W φ β ⟨x, η⟩).im x) ∧
    (∀ x : ℝ, x ≤ -R₁ → impIntIic x (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) ≤ M_im / (-x)) ∧
    (∀ x : ℝ, R₁ ≤ x → cauchyConst - impIntIic x (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) ≤ M_im / x) := by
  intro R₁ M_im
  have hcont_all := bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ
  have htail_all := bulkS_tail_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ
  have hR₁_ge2 : 2 ≤ R₁ := le_max_left _ _
  have hS_im_pos : ∀ t : ℝ, 0 < (bulkS p W φ β ⟨t, η⟩).im := fun t =>
    (bulkS_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨t, η⟩) hη).1
  have hS_im_cont : Continuous (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) :=
    continuous_slice_snd hη hcont_all.2.1
  have hS_im_tail : ∀ t : ℝ, R₁ ≤ |t| → |(bulkS p W φ β ⟨t, η⟩).im| ≤ M_im / t ^ 2 := fun t ht => by
    rw [abs_of_pos (hS_im_pos t)]
    have hz_abs : R₁ ≤ (Cx.mk t η).abs := by
      have h1 : |t| ≤ (Cx.mk t η).abs := Cx.abs_re_le ⟨t, η⟩
      exact ht.trans h1
    have hbd := (htail_all.2 ⟨t, η⟩ hη hz_abs).2
    have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; nlinarith [ht, hR₁_ge2]
    have hns : t ^ 2 ≤ (Cx.mk t η).normSq := by unfold Cx.normSq; linarith [sq_nonneg η]
    exact hbd.trans (div_le_div_of_nonneg_left (by positivity) ht2 hns)
  have hprops := impIntIic_props_of_continuous_tail hS_im_cont (by linarith) (by positivity) hS_im_tail
  -- Apply Rectangle 1 to H₁(w) = bulkS(w + iη) + (w + iη)⁻¹
  let H₁ : Cx → Cx := fun w => bulkS p W φ β (w + Cx.mk 0 η) + (w + Cx.mk 0 η)⁻¹
  let H₁' : Cx → Cx := fun w => bulkS' p W φ β (w + Cx.mk 0 η) - ((w + Cx.mk 0 η) ^ 2)⁻¹
  have hS_sh_re : ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) =
        fun q => (bulkS p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.1
  have hS_sh_im : ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) =
        fun q => (bulkS p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.1
  have hS'_sh_re : ContinuousOn (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) =
        fun q => (bulkS' p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.1
  have hS'_sh_im : ContinuousOn (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) =
        fun q => (bulkS' p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.2
  have hden_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 ≤ q.2} → q.1 ^ 2 + (q.2 + η) ^ 2 ≠ 0 := fun q hq =>
    ne_of_gt (by nlinarith [sq_nonneg q.1, show 0 < q.2 + η by linarith [Set.mem_setOf_eq.mp hq]])
  have hden_cont : Continuous (fun q : ℝ × ℝ => q.1 ^ 2 + (q.2 + η) ^ 2) :=
    (continuous_fst.pow 2).add ((continuous_snd.add continuous_const).pow 2)
  have hH1_re : ContinuousOn (fun q : ℝ × ℝ => (H₁ ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H₁ ⟨q.1, q.2⟩).re) =
        fun q => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re + q.1 / (q.1 ^ 2 + (q.2 + η) ^ 2) := by
      ext q; dsimp only [H₁]; simp [Cx.inv_re, Cx.normSq]
    rw [heq]; exact hS_sh_re.add (continuousOn_fst.div hden_cont.continuousOn hden_ne)
  have hH1_im : ContinuousOn (fun q : ℝ × ℝ => (H₁ ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H₁ ⟨q.1, q.2⟩).im) =
        fun q => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im + -(q.2 + η) / (q.1 ^ 2 + (q.2 + η) ^ 2) := by
      ext q; dsimp only [H₁]; simp [Cx.inv_im, Cx.normSq]
    rw [heq]; exact hS_sh_im.add ((continuousOn_snd.add continuousOn_const).neg.div hden_cont.continuousOn hden_ne)
  have hH1'_re : ContinuousOn (fun q : ℝ × ℝ => (H₁' ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H₁' ⟨q.1, q.2⟩).re) =
        fun q => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re -
          (q.1 ^ 2 - (q.2 + η) ^ 2) / (q.1 ^ 2 + (q.2 + η) ^ 2) ^ 2 := by
      ext q; dsimp only [H₁']; simp only [Cx.sub_re]
      congr 1
      have h := (inv_sq_sub_re_im q.1 0 (-(q.2 + η))).1
      have hrew : Cx.mk q.1 q.2 + Cx.mk 0 η = Cx.ofReal q.1 - Cx.mk 0 (-(q.2 + η)) := by ext <;> simp
      rw [hrew, h]; ring
    rw [heq]
    exact hS'_sh_re.sub ((((continuousOn_fst.pow 2).sub ((continuousOn_snd.add continuousOn_const).pow 2))).div
      (hden_cont.continuousOn.pow 2) fun q hq => pow_ne_zero 2 (hden_ne q hq))
  have hH1'_im : ContinuousOn (fun q : ℝ × ℝ => (H₁' ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H₁' ⟨q.1, q.2⟩).im) =
        fun q => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im -
          (-(2 * (q.2 + η) * q.1)) / (q.1 ^ 2 + (q.2 + η) ^ 2) ^ 2 := by
      ext q; dsimp only [H₁']; simp only [Cx.sub_im]
      congr 1
      have h := (inv_sq_sub_re_im q.1 0 (-(q.2 + η))).2
      have hrew : Cx.mk q.1 q.2 + Cx.mk 0 η = Cx.ofReal q.1 - Cx.mk 0 (-(q.2 + η)) := by ext <;> simp
      rw [hrew, h]; ring
    rw [heq]
    exact hS'_sh_im.sub ((((continuousOn_const.mul (continuousOn_snd.add continuousOn_const)).mul continuousOn_fst).neg).div
      (hden_cont.continuousOn.pow 2) fun q hq => pow_ne_zero 2 (hden_ne q hq))
  have hH1_deriv : ∀ x y : ℝ, 0 ≤ y → HasCxDerivAt H₁ (H₁' ⟨x, y⟩) ⟨x, y⟩ := fun x y hy => by
    have hyη : 0 < (Cx.mk x y + Cx.mk 0 η).im := by simp; linarith
    have h1 := hasCxDerivAt_shift (c := Cx.mk 0 η) (bulkS_hasCxDerivAt hp hp_sum hW_cont hW0 hW1 hφ hβ hyη)
    have hne : Cx.mk x y - Cx.mk 0 (-η) ≠ 0 := fun h0 => by
      have := congrArg Cx.im h0; simp at this; linarith
    have h2 := hasCxDerivAt_inv_sub hne
    have h2' : HasCxDerivAt (fun w => (w + Cx.mk 0 η)⁻¹) (-((Cx.mk x y + Cx.mk 0 η) ^ 2)⁻¹) ⟨x, y⟩ := by
      have hfn : (fun w : Cx => (w - Cx.mk 0 (-η))⁻¹) = fun w => (w + Cx.mk 0 η)⁻¹ := by
        funext w; congr 1; ext <;> simp [sub_eq_add_neg]
      have hd_eq : -((Cx.mk x y - Cx.mk 0 (-η)) ^ 2)⁻¹ = -((Cx.mk x y + Cx.mk 0 η) ^ 2)⁻¹ := by
        congr 3; ext <;> simp [sub_eq_add_neg]
      rwa [hfn, hd_eq] at h2
    have hadd := hasCxDerivAt_add h1 h2'
    simpa only [H₁', sub_eq_add_neg] using hadd
  set C₁ : ℝ := 2 * (1 + Real.sqrt φ) / β
  have hH1_bd : ∀ w : Cx, 0 ≤ w.im → ∀ R : ℝ, R₁ ≤ R → R ≤ (w + Cx.mk 0 η).abs → (H₁ w).abs ≤ C₁ / R ^ 2 := by
    intro w hw R hR hwR
    have hw_pos : 0 < (w + Cx.mk 0 η).im := by simp; linarith
    have hw_ne : w + Cx.mk 0 η ≠ 0 := fun h0 => by rw [h0, Cx.zero_im] at hw_pos; linarith
    have hrew : H₁ w = (1 + (w + Cx.mk 0 η) * bulkS p W φ β (w + Cx.mk 0 η)) / (w + Cx.mk 0 η) := by
      dsimp only [H₁]; field_simp [hw_ne]; ring
    rw [hrew, Cx.abs_div]
    have ht1 := (htail_all.2 (w + Cx.mk 0 η) hw_pos (hR.trans hwR)).1
    have hRpos : 0 < R := by linarith
    have hw_abs_pos : 0 < (w + Cx.mk 0 η).abs := lt_of_lt_of_le hRpos hwR
    calc (1 + (w + Cx.mk 0 η) * bulkS p W φ β (w + Cx.mk 0 η)).abs / (w + Cx.mk 0 η).abs
        ≤ (C₁ / (w + Cx.mk 0 η).abs) / (w + Cx.mk 0 η).abs := div_le_div_of_nonneg_right ht1 hw_abs_pos.le
      _ = C₁ / (w + Cx.mk 0 η).abs ^ 2 := by rw [div_div, sq]
      _ ≤ C₁ / R ^ 2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hRpos)
          (pow_le_pow_left₀ hRpos.le hwR 2)
  have hrect_im := (cauchy_rect_bottom_tendsto_zero (H := H₁) (H' := H₁') (R_min := R₁) (C_bd := C₁)
    (by positivity) hH1_re hH1_im hH1'_re hH1'_im hH1_deriv fun R hR => by
      have hR_ge : R₁ ≤ R := (le_max_right 1 R₁).trans hR
      have hR_pos : 0 < R := by linarith
      refine ⟨fun x _ => hH1_bd ⟨x, R⟩ hR_pos.le R hR_ge ?_,
        fun y hy => hH1_bd ⟨R, y⟩ hy.1 R hR_ge ?_,
        fun y hy => hH1_bd ⟨-R, y⟩ hy.1 R hR_ge ?_⟩
      · exact (show R ≤ |(Cx.mk x R + Cx.mk 0 η).im| by simp; rw [abs_of_pos (by linarith)]; linarith).trans (Cx.abs_im_le _)
      · exact (show R ≤ |(Cx.mk R y + Cx.mk 0 η).re| by simp; rw [abs_of_pos hR_pos]).trans (Cx.abs_re_le _)
      · exact (show R ≤ |(Cx.mk (-R) y + Cx.mk 0 η).re| by simp; rw [abs_of_pos hR_pos]).trans (Cx.abs_re_le _)).2
  -- Identify (cRInt (-R) R (H₁ ⟨t, 0⟩)).im = rInt (-R) R (Im S) - rInt (-R) R (η / (t^2 + η^2))
  have hcauchy_k := hasImpInt_cauchy_kernel 0 hη
  have hlim_S : Tendsto (fun R : ℝ => rInt (-R) R (fun t => (bulkS p W φ β ⟨t, η⟩).im)) atTop (𝓝 cauchyConst) := by
    have hsum := hrect_im.add hcauchy_k.2
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h1 := hasRInt_rInt (rIntegrable_of_continuousOn (by linarith : -R ≤ R) hS_im_cont.continuousOn)
    have h2 := hasRInt_rInt (hcauchy_k.1 R hR)
    have hsub := hasRInt_sub h1 h2
    have hcongr : HasRInt (fun t => (H₁ ⟨t, 0⟩).im) (-R) R
        (rInt (-R) R (fun t => (bulkS p W φ β ⟨t, η⟩).im) - rInt (-R) R (fun t => η / ((t - 0) ^ 2 + η ^ 2))) :=
      hasRInt_congr (by linarith) (fun t _ => by
        dsimp only [H₁]; simp only [Cx.add_im, Cx.inv_im, Cx.normSq, Cx.add_re, zero_add, add_zero, sub_zero]
        have hrew : Cx.mk t 0 + Cx.mk 0 η = Cx.mk t η := by ext <;> simp
        rw [hrew]; ring) hsub
    change rInt (-R) R (fun t => (H₁ ⟨t, 0⟩).im) + rInt (-R) R (fun t => η / ((t - 0) ^ 2 + η ^ 2)) = _
    rw [rInt_eq_of_hasRInt hcongr]; ring
  have hHasImp : HasImpInt (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) cauchyConst :=
    ⟨fun R hR => rIntegrable_of_continuousOn (by linarith) hS_im_cont.continuousOn, hlim_S⟩
  have himp_eq : impInt (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) = cauchyConst :=
    impInt_eq_of_hasImpInt hHasImp
  refine ⟨hHasImp, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1,
    fun x hx => (le_abs_self _).trans (hprops.2.2.2.2.1 x hx),
    fun x hx => ?_⟩
  rw [← himp_eq]
  exact (le_abs_self _).trans (hprops.2.2.2.2.2 x hx)

/-- Regularized probability law `F_η` for `η > 0` with density `cauchyConst⁻¹ * Im bulkS(t + iη)`. -/
private noncomputable def bulkLawApprox {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) : ProbLaw :=
  let htm := bulkS_im_total_mass hp hp_sum hW_cont hW0 hW1 hφ hβ hη
  let g : ℝ → ℝ := fun t => (bulkS p W φ β ⟨t, η⟩).im
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t =>
    (bulkS_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨t, η⟩) hη).1
  have hg_cont : Continuous g :=
    continuous_slice_snd hη (bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ).2.1
  have hiic_nn : ∀ x : ℝ, 0 ≤ impIntIic x g := fun x =>
    ge_of_tendsto (hasImpIntIic_impIntIic (htm.2.1 x)).2 ((eventually_ge_atTop (0 : ℝ)).mono fun R hR => by
      simpa using hasRInt_mono (by linarith) (hasRInt_const 0 (x - R) x)
        (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith) hg_cont.continuousOn))
        fun t _ => (hg_pos t).le)
  have hiic_le : ∀ x : ℝ, impIntIic x g ≤ cauchyConst := fun x => by
    have harg : Tendsto (fun R : ℝ => x + R) atTop atTop := (tendsto_const_nhds (x := x)).add_atTop tendsto_id
    refine le_of_tendsto_of_tendsto ((hasImpIntIic_impIntIic (htm.2.1 x)).2.comp harg) htm.1.2 ?_
    filter_upwards [eventually_ge_atTop (|x| + 1)] with R hR
    dsimp only [Function.comp_apply]
    have hrew : x - (x + R) = -R := by ring
    rw [hrew]
    have hsp := rInt_add_adjacent_of_continuousOn (a := -R) (c := x) (b := R)
      (by linarith [neg_abs_le x]) (by linarith [le_abs_self x]) hg_cont.continuousOn
    have hnn : 0 ≤ rInt x R g := by
      simpa using hasRInt_mono (by linarith [le_abs_self x]) (hasRInt_const 0 x R)
        (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith [le_abs_self x]) hg_cont.continuousOn))
        fun t _ => (hg_pos t).le
    linarith
  { cdf := fun x => cauchyConst⁻¹ * impIntIic x g
    mono := fun x y hxy => by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr cauchyConst_pos.le)
      have hnn : 0 ≤ rInt x y g := by
        simpa using hasRInt_mono hxy (hasRInt_const 0 x y)
          (hasRInt_rInt (rIntegrable_of_continuousOn hxy hg_cont.continuousOn)) fun t _ => (hg_pos t).le
      linarith [htm.2.2.1 x y hxy]
    right_cont := fun x =>
      (hasDerivAt_const_mul_real cauchyConst⁻¹ (htm.2.2.2.1 x)).continuousAt.continuousWithinAt
    tendsto_bot := by
      set R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
      set C_t : ℝ := cauchyConst⁻¹ * (2 * (1 + Real.sqrt φ) ^ 2 * η)
      have hdom : Tendsto (fun x : ℝ => C_t * (-x)⁻¹) atBot (𝓝 0) := by
        have hneg : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
        simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hneg).const_mul C_t
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_le_atBot (-R₁)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr cauchyConst_pos.le) (hiic_nn x))]
      have hbd := htm.2.2.2.2.1 x hx
      have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr cauchyConst_pos.le)
      simpa [C_t, div_eq_mul_inv, mul_assoc] using hmul
    tendsto_top := by
      set R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
      set C_t : ℝ := cauchyConst⁻¹ * (2 * (1 + Real.sqrt φ) ^ 2 * η)
      have hdiff0 : Tendsto (fun x : ℝ => 1 - cauchyConst⁻¹ * impIntIic x g) atTop (𝓝 0) := by
        have hdom : Tendsto (fun x : ℝ => C_t * x⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C_t
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [eventually_ge_atTop R₁] with x hx
        have hnn : 0 ≤ 1 - cauchyConst⁻¹ * impIntIic x g := by
          have h1 := mul_le_mul_of_nonneg_left (hiic_le x) (inv_nonneg.mpr cauchyConst_pos.le)
          rw [inv_mul_cancel₀ cauchyConst_pos.ne'] at h1; linarith
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have heq : 1 - cauchyConst⁻¹ * impIntIic x g = cauchyConst⁻¹ * (cauchyConst - impIntIic x g) := by
          field_simp [cauchyConst_pos.ne']
        rw [heq]
        have hbd := htm.2.2.2.2.2 x hx
        have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr cauchyConst_pos.le)
        simpa [C_t, div_eq_mul_inv, mul_assoc] using hmul
      have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hdiff0
      rw [sub_zero] at hlim
      exact hlim.congr fun x => by ring }

private lemma bulkLawApprox_tails {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) :
    let R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
    let C_tail : ℝ := 2 * (1 + Real.sqrt φ) ^ 2 / cauchyConst
    let Fη := bulkLawApprox hp hp_sum hW_cont hW0 hW1 hφ hβ hη
    (∀ R : ℝ, R₁ ≤ R → Fη.cdf (-R) ≤ C_tail * η / R) ∧
    (∀ R : ℝ, R₁ ≤ R → 1 - Fη.cdf R ≤ C_tail * η / R) := by
  intro R₁ C_tail Fη
  have htm := bulkS_im_total_mass hp hp_sum hW_cont hW0 hW1 hφ hβ hη
  constructor
  · intro R hR
    have h1 := mul_le_mul_of_nonneg_left (htm.2.2.2.2.1 (-R) (by linarith)) (inv_nonneg.mpr cauchyConst_pos.le)
    rw [neg_neg] at h1
    dsimp only [Fη, bulkLawApprox]
    exact h1.trans_eq (by simp only [C_tail, div_eq_mul_inv]; ring)
  · intro R hR
    have h1 := mul_le_mul_of_nonneg_left (htm.2.2.2.2.2 R hR) (inv_nonneg.mpr cauchyConst_pos.le)
    dsimp only [Fη, bulkLawApprox]
    have heq : 1 - cauchyConst⁻¹ * impIntIic R (fun t => (bulkS p W φ β ⟨t, η⟩).im) =
        cauchyConst⁻¹ * (cauchyConst - impIntIic R (fun t => (bulkS p W φ β ⟨t, η⟩).im)) := by
      field_simp [cauchyConst_pos.ne']
    rw [heq]
    exact h1.trans_eq (by simp only [C_tail, div_eq_mul_inv]; ring)

/-! #### Rectangles 2 & 3 + FTC IBP: `F_η.stieltjes z₀ = bulkS (z₀ + iη)` -/

/-- Rectangle 2 conjugated: `∫_{-R}^R (bulkS ⟨t, η⟩).conj / (t - z₀) dt → 0` as `R → ∞`. -/
private lemma bulkS_rect2_conj_zero {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) {z₀ : Cx} (hz₀ : 0 < z₀.im) :
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => (bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀))).re) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => (bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀))).im) atTop (𝓝 0) := by
  have hcont_all := bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ
  have htail_all := bulkS_tail_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ
  let z0b : Cx := z₀.conj
  let K : Cx → Cx := fun w => bulkS p W φ β (w + Cx.mk 0 η) / (w - z0b)
  let K' : Cx → Cx := fun w =>
    (bulkS' p W φ β (w + Cx.mk 0 η) * (w - z0b) - bulkS p W φ β (w + Cx.mk 0 η)) / (w - z0b) ^ 2
  have hS_re : ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) = fun q => (bulkS p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.1
  have hS_im : ContinuousOn (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) = fun q => (bulkS p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.1
  have hS'_re : ContinuousOn (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) = fun q => (bulkS' p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.1
  have hS'_im : ContinuousOn (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) = fun q => (bulkS' p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.2
  have hdz_re : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).re) {q | 0 ≤ q.2} :=
    continuousOn_fst.sub continuousOn_const
  have hdz_im : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).im) {q | 0 ≤ q.2} :=
    continuousOn_snd.sub continuousOn_const
  have hdz_ns : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).normSq) {q | 0 ≤ q.2} :=
    (hdz_re.pow 2).add (hdz_im.pow 2)
  have hdz_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 ≤ q.2} → (Cx.mk q.1 q.2 - z0b).normSq ≠ 0 := fun q hq => by
    have him : 0 < (Cx.mk q.1 q.2 - z0b).im := by dsimp only [z0b]; simp; linarith [Set.mem_setOf_eq.mp hq]
    exact (Cx.normSq_pos fun h0 => by rw [h0, Cx.zero_im] at him; linarith).ne'
  have hKre : ContinuousOn (fun q : ℝ × ℝ => (K ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (K ⟨q.1, q.2⟩).re) = fun q =>
        ((bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re * (Cx.mk q.1 q.2 - z0b).re +
         (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im * (Cx.mk q.1 q.2 - z0b).im) / (Cx.mk q.1 q.2 - z0b).normSq := by
      ext q; dsimp only [K]; exact Cx.div_re _ _
    rw [heq]; exact ((hS_re.mul hdz_re).add (hS_im.mul hdz_im)).div hdz_ns hdz_ne
  have hKim : ContinuousOn (fun q : ℝ × ℝ => (K ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (K ⟨q.1, q.2⟩).im) = fun q =>
        ((bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im * (Cx.mk q.1 q.2 - z0b).re -
         (bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re * (Cx.mk q.1 q.2 - z0b).im) / (Cx.mk q.1 q.2 - z0b).normSq := by
      ext q; dsimp only [K]; exact Cx.div_im _ _
    rw [heq]; exact ((hS_im.mul hdz_re).sub (hS_re.mul hdz_im)).div hdz_ns hdz_ne
  have hnum_re : ContinuousOn (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) -
      bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re) {q | 0 ≤ q.2} :=
    ((hS'_re.mul hdz_re).sub (hS'_im.mul hdz_im)).sub hS_re
  have hnum_im : ContinuousOn (fun q : ℝ × ℝ => (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) -
      bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im) {q | 0 ≤ q.2} :=
    ((hS'_re.mul hdz_im).add (hS'_im.mul hdz_re)).sub hS_im
  have hsq_re : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).re) =
        fun q => (Cx.mk q.1 q.2 - z0b).re ^ 2 - (Cx.mk q.1 q.2 - z0b).im ^ 2 := by ext q; rw [sq]; simp [Cx.mul_re]; ring
    rw [heq]; exact (hdz_re.pow 2).sub (hdz_im.pow 2)
  have hsq_im : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).im) =
        fun q => 2 * ((Cx.mk q.1 q.2 - z0b).re * (Cx.mk q.1 q.2 - z0b).im) := by ext q; rw [sq]; simp [Cx.mul_im]; ring
    rw [heq]; exact continuousOn_const.mul (hdz_re.mul hdz_im)
  have hsq_ns : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq) {q | 0 ≤ q.2} :=
    (hsq_re.pow 2).add (hsq_im.pow 2)
  have hsq_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 ≤ q.2} → ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq ≠ 0 := fun q hq => by
    rw [sq, Cx.normSq_mul]; exact mul_ne_zero (hdz_ne q hq) (hdz_ne q hq)
  have hK're : ContinuousOn (fun q : ℝ × ℝ => (K' ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (K' ⟨q.1, q.2⟩).re) = fun q =>
        ((bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) - bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re *
          ((Cx.mk q.1 q.2 - z0b) ^ 2).re +
         (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) - bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im *
          ((Cx.mk q.1 q.2 - z0b) ^ 2).im) / ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq := by
      ext q; dsimp only [K']; exact Cx.div_re _ _
    rw [heq]; exact ((hnum_re.mul hsq_re).add (hnum_im.mul hsq_im)).div hsq_ns hsq_ne
  have hK'im : ContinuousOn (fun q : ℝ × ℝ => (K' ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (K' ⟨q.1, q.2⟩).im) = fun q =>
        ((bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) - bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).im *
          ((Cx.mk q.1 q.2 - z0b) ^ 2).re -
         (bulkS' p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η) * (Cx.mk q.1 q.2 - z0b) - bulkS p W φ β (Cx.mk q.1 q.2 + Cx.mk 0 η)).re *
          ((Cx.mk q.1 q.2 - z0b) ^ 2).im) / ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq := by
      ext q; dsimp only [K']; exact Cx.div_im _ _
    rw [heq]; exact ((hnum_im.mul hsq_re).sub (hnum_re.mul hsq_im)).div hsq_ns hsq_ne
  have hK_deriv : ∀ x y : ℝ, 0 ≤ y → HasCxDerivAt K (K' ⟨x, y⟩) ⟨x, y⟩ := fun x y hy => by
    have hyη : 0 < (Cx.mk x y + Cx.mk 0 η).im := by simp; linarith
    have hne : Cx.mk x y - z0b ≠ 0 := fun h0 => by
      have := congrArg Cx.im h0; dsimp only [z0b] at this; simp at this; linarith
    exact hasCxDerivAt_div_sub (hasCxDerivAt_shift (c := Cx.mk 0 η)
      (bulkS_hasCxDerivAt hp hp_sum hW_cont hW0 hW1 hφ hβ hyη)) hne
  have hK_bd : ∀ w : Cx, 0 ≤ w.im → ∀ R : ℝ, 2 * z₀.abs + 2 ≤ R → R ≤ w.abs → R ≤ (w + Cx.mk 0 η).abs →
      (K w).abs ≤ (2 * (1 + Real.sqrt φ)) / R ^ 2 := by
    intro w hw R hR hwR hwηR
    have hRpos : 0 < R := by linarith [Cx.abs_nonneg z₀]
    have hnum : (bulkS p W φ β (w + Cx.mk 0 η)).abs ≤ (1 + Real.sqrt φ) / R :=
      (htail_all.1 (w + Cx.mk 0 η) (by simp; linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) hRpos hwηR)
    have hden : R / 2 ≤ (w - z0b).abs := by
      have h1 := Cx.abs_sub_abs_le w z0b
      rw [show z0b.abs = z₀.abs from Cx.abs_conj z₀] at h1
      linarith
    dsimp only [K]; rw [Cx.abs_div]
    calc (bulkS p W φ β (w + Cx.mk 0 η)).abs / (w - z0b).abs
        ≤ ((1 + Real.sqrt φ) / R) / (R / 2) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (2 * (1 + Real.sqrt φ)) / R ^ 2 := by field_simp [hRpos.ne']
  have hlim := cauchy_rect_bottom_tendsto_zero (H := K) (H' := K') (R_min := 2 * z₀.abs + 2)
    (C_bd := 2 * (1 + Real.sqrt φ)) (by positivity) hKre hKim hK're hK'im hK_deriv fun R hR => by
      have hR_ge : 2 * z₀.abs + 2 ≤ R := (le_max_right 1 _).trans hR
      have hR_pos : 0 < R := by linarith [Cx.abs_nonneg z₀]
      refine ⟨fun x _ => hK_bd ⟨x, R⟩ hR_pos.le R hR_ge
          ((show R ≤ |(Cx.mk x R).im| by simp [abs_of_pos hR_pos]).trans (Cx.abs_im_le _))
          ((show R ≤ |(Cx.mk x R + Cx.mk 0 η).im| by simp; rw [abs_of_pos (by linarith)]; linarith).trans (Cx.abs_im_le _)),
        fun y hy => hK_bd ⟨R, y⟩ hy.1 R hR_ge
          ((show R ≤ |(Cx.mk R y).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))
          ((show R ≤ |(Cx.mk R y + Cx.mk 0 η).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _)),
        fun y hy => hK_bd ⟨-R, y⟩ hy.1 R hR_ge
          ((show R ≤ |(Cx.mk (-R) y).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))
          ((show R ≤ |(Cx.mk (-R) y + Cx.mk 0 η).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))⟩
  -- Conjugate the bottom integral: (cRInt K).re = cRInt (K.conj).re, -(cRInt K).im = cRInt (K.conj).im
  have hconj_eq : ∀ t : ℝ, (K ⟨t, 0⟩).conj = (bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀) := fun t => by
    dsimp only [K, z0b]
    have hrew : Cx.mk t 0 + Cx.mk 0 η = Cx.mk t η := by ext <;> simp
    rw [hrew]
    ext
    · simp [Cx.div_re, Cx.normSq, Cx.conj]
    · simp [Cx.div_im, Cx.normSq, Cx.conj]; ring
  constructor
  · refine hlim.1.congr fun R => ?_
    change rInt (-R) R (fun t => (K ⟨t, 0⟩).re) = rInt (-R) R (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).re)
    congr 1; ext t; rw [← hconj_eq t]; rfl
  · have hneg := hlim.2.neg; rw [neg_zero] at hneg
    refine hneg.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hint : RIntegrable (fun t => (K ⟨t, 0⟩).im) (-R) R :=
      rIntegrable_of_continuousOn (by linarith) (continuousOn_slice_zero hKim)
    have h1 := hasRInt_neg (hasRInt_rInt hint)
    have h2 : HasRInt (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).im) (-R) R
        (-rInt (-R) R (fun t => (K ⟨t, 0⟩).im)) :=
      hasRInt_congr (by linarith) (fun t _ => by rw [← hconj_eq t]; rfl) h1
    exact (rInt_eq_of_hasRInt h2).symm

/-- Rectangle 3: `∫_{-R}^R bulkS ⟨t, η⟩ / (t - z₀) dt → 2 i * cauchyConst * bulkS (z₀ + iη)`. -/
private lemma bulkS_rect3_limit {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) {z₀ : Cx} (hz₀ : 0 < z₀.im) :
    let L : Cx := Cx.mk 0 (2 * cauchyConst) * bulkS p W φ β (z₀ + Cx.mk 0 η)
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀))).re) atTop (𝓝 L.re) ∧
    Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀))).im) atTop (𝓝 L.im) := by
  intro L
  have hcont_all := bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ
  have htail_all := bulkS_tail_bounds hp hp_sum hW_cont hW0 hW1 hφ hβ
  let z0b : Cx := z₀.conj
  let Sη : Cx → Cx := fun w => bulkS p W φ β (w + Cx.mk 0 η)
  let Sη' : Cx → Cx := fun w => bulkS' p W φ β (w + Cx.mk 0 η)
  let H : Cx → Cx := fun w =>
    open Classical in
    if w = z₀ then Sη' z₀ + Sη z₀ / (z₀ - z0b)
    else (Sη w - Sη z₀) / (w - z₀) + Sη z₀ / (w - z0b)
  let H' : Cx → Cx := fun w =>
    (Sη' w * (w - z₀) - (Sη w - Sη z₀)) / (w - z₀) ^ 2 - Sη z₀ / (w - z0b) ^ 2
  have hS_re : ContinuousOn (fun q : ℝ × ℝ => (Sη ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (Sη ⟨q.1, q.2⟩).re) = fun q => (bulkS p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; dsimp only [Sη]; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.1
  have hS_im : ContinuousOn (fun q : ℝ × ℝ => (Sη ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (Sη ⟨q.1, q.2⟩).im) = fun q => (bulkS p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; dsimp only [Sη]; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.1
  have hS'_re : ContinuousOn (fun q : ℝ × ℝ => (Sη' ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (Sη' ⟨q.1, q.2⟩).re) = fun q => (bulkS' p W φ β ⟨q.1, q.2 + η⟩).re := by
      ext q; dsimp only [Sη']; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.1
  have hS'_im : ContinuousOn (fun q : ℝ × ℝ => (Sη' ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (Sη' ⟨q.1, q.2⟩).im) = fun q => (bulkS' p W φ β ⟨q.1, q.2 + η⟩).im := by
      ext q; dsimp only [Sη']; congr 2; ext <;> simp
    rw [heq]; exact continuousOn_comp_shift_snd hη hcont_all.2.2.2
  -- Continuity of second term Sη z₀ / (w - z0b) on {0 ≤ q.2}
  have hdb_re : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).re) {q | 0 ≤ q.2} :=
    continuousOn_fst.sub continuousOn_const
  have hdb_im : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).im) {q | 0 ≤ q.2} :=
    continuousOn_snd.sub continuousOn_const
  have hdb_ns : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z0b).normSq) {q | 0 ≤ q.2} :=
    (hdb_re.pow 2).add (hdb_im.pow 2)
  have hdb_ne : ∀ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | 0 ≤ q.2} → (Cx.mk q.1 q.2 - z0b).normSq ≠ 0 := fun q hq => by
    have him : 0 < (Cx.mk q.1 q.2 - z0b).im := by dsimp only [z0b]; simp; linarith [Set.mem_setOf_eq.mp hq]
    exact (Cx.normSq_pos fun h0 => by rw [h0, Cx.zero_im] at him; linarith).ne'
  have hT2_re : ContinuousOn (fun q : ℝ × ℝ => (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).re) = fun q =>
        ((Sη z₀).re * (Cx.mk q.1 q.2 - z0b).re + (Sη z₀).im * (Cx.mk q.1 q.2 - z0b).im) / (Cx.mk q.1 q.2 - z0b).normSq := by
      ext q; exact Cx.div_re _ _
    rw [heq]; exact ((continuousOn_const.mul hdb_re).add (continuousOn_const.mul hdb_im)).div hdb_ns hdb_ne
  have hT2_im : ContinuousOn (fun q : ℝ × ℝ => (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).im) = fun q =>
        ((Sη z₀).im * (Cx.mk q.1 q.2 - z0b).re - (Sη z₀).re * (Cx.mk q.1 q.2 - z0b).im) / (Cx.mk q.1 q.2 - z0b).normSq := by
      ext q; exact Cx.div_im _ _
    rw [heq]; exact ((continuousOn_const.mul hdb_re).sub (continuousOn_const.mul hdb_im)).div hdb_ns hdb_ne
  -- Continuity of first term Q(w) := if w = z₀ then Sη' z₀ else (Sη w - Sη z₀) / (w - z₀) on {0 ≤ q.2}
  let Q : Cx → Cx := fun w => open Classical in if w = z₀ then Sη' z₀ else (Sη w - Sη z₀) / (w - z₀)
  have hQ_cont : ContinuousOn (fun q : ℝ × ℝ => (Q ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} ∧
      ContinuousOn (fun q : ℝ × ℝ => (Q ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have hd_re : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z₀).re) ({q | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) :=
      continuousOn_fst.sub continuousOn_const
    have hd_im : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z₀).im) ({q | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) :=
      continuousOn_snd.sub continuousOn_const
    have hd_ns : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z₀).normSq) ({q | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) :=
      (hd_re.pow 2).add (hd_im.pow 2)
    have hd_ne : ∀ q : ℝ × ℝ, q ∈ ({q : ℝ × ℝ | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) → (Cx.mk q.1 q.2 - z₀).normSq ≠ 0 := fun q hq =>
      (Cx.normSq_pos fun h0 => by
        have hmk : Cx.mk q.1 q.2 = z₀ := sub_eq_zero.mp h0
        exact hq.2 (Set.mem_singleton_iff.mpr (Prod.ext (congrArg Cx.re hmk) (congrArg Cx.im hmk)))).ne'
    have hQoff_re : ContinuousOn (fun q : ℝ × ℝ => ((Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀)).re)
        ({q | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) := by
      have heq : (fun q : ℝ × ℝ => ((Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀)).re) = fun q =>
          (((Sη ⟨q.1, q.2⟩).re - (Sη z₀).re) * (Cx.mk q.1 q.2 - z₀).re +
           ((Sη ⟨q.1, q.2⟩).im - (Sη z₀).im) * (Cx.mk q.1 q.2 - z₀).im) / (Cx.mk q.1 q.2 - z₀).normSq := by
        ext q; exact Cx.div_re _ _
      rw [heq]
      exact (((hS_re.mono Set.diff_subset).sub continuousOn_const).mul hd_re |>.add
        (((hS_im.mono Set.diff_subset).sub continuousOn_const).mul hd_im)).div hd_ns hd_ne
    have hQoff_im : ContinuousOn (fun q : ℝ × ℝ => ((Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀)).im)
        ({q | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) := by
      have heq : (fun q : ℝ × ℝ => ((Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀)).im) = fun q =>
          (((Sη ⟨q.1, q.2⟩).im - (Sη z₀).im) * (Cx.mk q.1 q.2 - z₀).re -
           ((Sη ⟨q.1, q.2⟩).re - (Sη z₀).re) * (Cx.mk q.1 q.2 - z₀).im) / (Cx.mk q.1 q.2 - z₀).normSq := by
        ext q; exact Cx.div_im _ _
      rw [heq]
      exact (((hS_im.mono Set.diff_subset).sub continuousOn_const).mul hd_re |>.sub
        (((hS_re.mono Set.diff_subset).sub continuousOn_const).mul hd_im)).div hd_ns hd_ne
    have hpt : ∀ q₀ : ℝ × ℝ, 0 ≤ q₀.2 →
        ContinuousWithinAt (fun q : ℝ × ℝ => (Q ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} q₀ ∧
        ContinuousWithinAt (fun q : ℝ × ℝ => (Q ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} q₀ := by
      intro q₀ hq₀
      by_cases hqz : q₀ = (z₀.re, z₀.im)
      · subst hqz
        have hd0 := hasCxDerivAt_shift (c := Cx.mk 0 η)
          (bulkS_hasCxDerivAt hp hp_sum hW_cont hW0 hW1 hφ hβ (z := z₀ + Cx.mk 0 η) (by simp; linarith))
        have hQ_at : ∀ ε > 0, ∃ δ > 0, ∀ q : ℝ × ℝ, dist q (z₀.re, z₀.im) < δ → (Q ⟨q.1, q.2⟩ - Q z₀).abs < ε := by
          intro ε hε
          obtain ⟨δ, hδ, hδp⟩ := hd0 (ε / 2) (by positivity)
          refine ⟨δ / 2, by positivity, fun q hq => ?_⟩
          have hdz : (Cx.mk q.1 q.2 - z₀).abs < δ := by
            have hle : (Cx.mk q.1 q.2 - z₀).abs ≤ 2 * dist q (z₀.re, z₀.im) := by
              rw [Cx.abs, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
              unfold Cx.normSq; simp only [Cx.sub_re, Cx.sub_im]
              have h1 : |q.1 - z₀.re| ≤ dist q (z₀.re, z₀.im) := by rw [← Real.dist_eq]; exact le_max_left _ _
              have h2 : |q.2 - z₀.im| ≤ dist q (z₀.re, z₀.im) := by rw [← Real.dist_eq]; exact le_max_right _ _
              have s1 : (q.1 - z₀.re) ^ 2 ≤ dist q (z₀.re, z₀.im) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              have s2 : (q.2 - z₀.im) ^ 2 ≤ dist q (z₀.re, z₀.im) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
              nlinarith
            linarith
          by_cases heq : Cx.mk q.1 q.2 = z₀
          · rw [heq, sub_self, show (0 : Cx).abs = 0 by simp [Cx.abs, Cx.normSq]]; exact hε
          · have hne : Cx.mk q.1 q.2 - z₀ ≠ 0 := sub_ne_zero.mpr heq
            have hQ1 : Q ⟨q.1, q.2⟩ = (Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀) := by
              dsimp only [Q]; exact if_neg heq
            have hQ2 : Q z₀ = Sη' z₀ := by dsimp only [Q]; exact if_pos rfl
            rw [hQ1, hQ2]
            have hrew : (Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀) - Sη' z₀ =
                (Sη ⟨q.1, q.2⟩ - Sη z₀ - Sη' z₀ * (Cx.mk q.1 q.2 - z₀)) / (Cx.mk q.1 q.2 - z₀) := by
              field_simp [hne]
            rw [hrew, Cx.abs_div]
            have hb := hδp ⟨q.1, q.2⟩ hdz
            have hpos : 0 < (Cx.mk q.1 q.2 - z₀).abs := Cx.abs_pos hne
            calc _ ≤ (ε / 2 * (Cx.mk q.1 q.2 - z₀).abs) / (Cx.mk q.1 q.2 - z₀).abs :=
                  div_le_div_of_nonneg_right hb hpos.le
              _ = ε / 2 := by field_simp [hpos.ne']
              _ < ε := by linarith
        constructor
        · rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ, hδ, hq⟩ := hQ_at ε hε
          refine ⟨δ, hδ, fun q _ hd => ?_⟩
          rw [Real.dist_eq, ← Cx.sub_re]
          exact (Cx.abs_re_le _).trans_lt (hq q hd)
        · rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ, hδ, hq⟩ := hQ_at ε hε
          refine ⟨δ, hδ, fun q _ hd => ?_⟩
          rw [Real.dist_eq, ← Cx.sub_im]
          exact (Cx.abs_im_le _).trans_lt (hq q hd)
      · have hopen : IsOpen ({q : ℝ × ℝ | q ≠ (z₀.re, z₀.im)}) := isOpen_ne
        have hnhds : ({q : ℝ × ℝ | q ≠ (z₀.re, z₀.im)}) ∈ 𝓝 q₀ := hopen.mem_nhds hqz
        have hmem_diff : q₀ ∈ {q : ℝ × ℝ | 0 ≤ q.2} \ {(z₀.re, z₀.im)} := ⟨hq₀, fun h => hqz (Set.mem_singleton_iff.mp h)⟩
        have hsub_nhds : ({q : ℝ × ℝ | 0 ≤ q.2} \ {(z₀.re, z₀.im)}) ∈ 𝓝[{q | 0 ≤ q.2}] q₀ := by
          rw [mem_nhdsWithin]
          exact ⟨{q | q ≠ (z₀.re, z₀.im)}, hopen, hqz, fun q hq => ⟨hq.2, fun h => hq.1 (Set.mem_singleton_iff.mp h)⟩⟩
        have hcongr : ∀ q ∈ {q : ℝ × ℝ | 0 ≤ q.2} \ {(z₀.re, z₀.im)},
            Q ⟨q.1, q.2⟩ = (Sη ⟨q.1, q.2⟩ - Sη z₀) / (Cx.mk q.1 q.2 - z₀) := fun q hq => by
          dsimp only [Q]
          refine if_neg fun heq => hq.2 (Set.mem_singleton_iff.mpr (Prod.ext (congrArg Cx.re heq) (congrArg Cx.im heq)))
        constructor
        · have hc := (hQoff_re q₀ hmem_diff).mono_of_mem_nhdsWithin hsub_nhds
          refine hc.congr_of_eventuallyEq ?_ (by rw [hcongr q₀ hmem_diff])
          filter_upwards [hsub_nhds] with q hq; rw [hcongr q hq]
        · have hc := (hQoff_im q₀ hmem_diff).mono_of_mem_nhdsWithin hsub_nhds
          refine hc.congr_of_eventuallyEq ?_ (by rw [hcongr q₀ hmem_diff])
          filter_upwards [hsub_nhds] with q hq; rw [hcongr q hq]
    exact ⟨fun q hq => (hpt q hq).1, fun q hq => (hpt q hq).2⟩
  have hHre : ContinuousOn (fun q : ℝ × ℝ => (H ⟨q.1, q.2⟩).re) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H ⟨q.1, q.2⟩).re) = fun q => (Q ⟨q.1, q.2⟩).re + (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).re := by
      ext q; dsimp only [H, Q]; split_ifs with h
      · rw [h]; rfl
      · rfl
    rw [heq]; exact hQ_cont.1.add hT2_re
  have hHim : ContinuousOn (fun q : ℝ × ℝ => (H ⟨q.1, q.2⟩).im) {q | 0 ≤ q.2} := by
    have heq : (fun q : ℝ × ℝ => (H ⟨q.1, q.2⟩).im) = fun q => (Q ⟨q.1, q.2⟩).im + (Sη z₀ / (Cx.mk q.1 q.2 - z0b)).im := by
      ext q; dsimp only [H, Q]; split_ifs with h
      · rw [h]; rfl
      · rfl
    rw [heq]; exact hQ_cont.2.add hT2_im
  -- Continuity of H' off (z₀.re, z₀.im)
  set D_off : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2} \ {(z₀.re, z₀.im)}
  have hH're_im : ContinuousOn (fun q : ℝ × ℝ => (H' ⟨q.1, q.2⟩).re) D_off ∧
      ContinuousOn (fun q : ℝ × ℝ => (H' ⟨q.1, q.2⟩).im) D_off := by
    have hdz0_re : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z₀).re) D_off := continuousOn_fst.sub continuousOn_const
    have hdz0_im : ContinuousOn (fun q : ℝ × ℝ => (Cx.mk q.1 q.2 - z₀).im) D_off := continuousOn_snd.sub continuousOn_const
    have hdz0_ne : ∀ q ∈ D_off, (Cx.mk q.1 q.2 - z₀).normSq ≠ 0 := fun q hq =>
      (Cx.normSq_pos fun h0 => by
        have hmk : Cx.mk q.1 q.2 = z₀ := sub_eq_zero.mp h0
        exact hq.2 (Set.mem_singleton_iff.mpr (Prod.ext (congrArg Cx.re hmk) (congrArg Cx.im hmk)))).ne'
    have hn1_re : ContinuousOn (fun q : ℝ × ℝ => (Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).re) D_off :=
      (((hS'_re.mono Set.diff_subset).mul hdz0_re).sub ((hS'_im.mono Set.diff_subset).mul hdz0_im)).sub
        ((hS_re.mono Set.diff_subset).sub continuousOn_const)
    have hn1_im : ContinuousOn (fun q : ℝ × ℝ => (Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).im) D_off :=
      (((hS'_re.mono Set.diff_subset).mul hdz0_im).add ((hS'_im.mono Set.diff_subset).mul hdz0_re)).sub
        ((hS_im.mono Set.diff_subset).sub continuousOn_const)
    have hsq0_re : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z₀) ^ 2).re) D_off := by
      have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z₀) ^ 2).re) = fun q => (Cx.mk q.1 q.2 - z₀).re ^ 2 - (Cx.mk q.1 q.2 - z₀).im ^ 2 := by
        ext q; rw [sq]; simp [Cx.mul_re]; ring
      rw [heq]; exact (hdz0_re.pow 2).sub (hdz0_im.pow 2)
    have hsq0_im : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z₀) ^ 2).im) D_off := by
      have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z₀) ^ 2).im) = fun q => 2 * ((Cx.mk q.1 q.2 - z₀).re * (Cx.mk q.1 q.2 - z₀).im) := by
        ext q; rw [sq]; simp [Cx.mul_im]; ring
      rw [heq]; exact continuousOn_const.mul (hdz0_re.mul hdz0_im)
    have hsq0_ns := (hsq0_re.pow 2).add (hsq0_im.pow 2)
    have hsq0_ne : ∀ q ∈ D_off, ((Cx.mk q.1 q.2 - z₀) ^ 2).normSq ≠ 0 := fun q hq => by
      rw [sq, Cx.normSq_mul]; exact mul_ne_zero (hdz0_ne q hq) (hdz0_ne q hq)
    have hsqb_re : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).re) D_off := by
      have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).re) = fun q => (Cx.mk q.1 q.2 - z0b).re ^ 2 - (Cx.mk q.1 q.2 - z0b).im ^ 2 := by
        ext q; rw [sq]; simp [Cx.mul_re]; ring
      rw [heq]; exact ((hdb_re.mono Set.diff_subset).pow 2).sub ((hdb_im.mono Set.diff_subset).pow 2)
    have hsqb_im : ContinuousOn (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).im) D_off := by
      have heq : (fun q : ℝ × ℝ => ((Cx.mk q.1 q.2 - z0b) ^ 2).im) = fun q => 2 * ((Cx.mk q.1 q.2 - z0b).re * (Cx.mk q.1 q.2 - z0b).im) := by
        ext q; rw [sq]; simp [Cx.mul_im]; ring
      rw [heq]; exact continuousOn_const.mul ((hdb_re.mono Set.diff_subset).mul (hdb_im.mono Set.diff_subset))
    have hsqb_ns := (hsqb_re.pow 2).add (hsqb_im.pow 2)
    have hsqb_ne : ∀ q ∈ D_off, ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq ≠ 0 := fun q hq => by
      rw [sq, Cx.normSq_mul]; exact mul_ne_zero (hdb_ne q hq.1) (hdb_ne q hq.1)
    constructor
    · have heq : (fun q : ℝ × ℝ => (H' ⟨q.1, q.2⟩).re) = fun q =>
          ((Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).re * ((Cx.mk q.1 q.2 - z₀) ^ 2).re +
           (Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).im * ((Cx.mk q.1 q.2 - z₀) ^ 2).im) /
            ((Cx.mk q.1 q.2 - z₀) ^ 2).normSq -
          ((Sη z₀).re * ((Cx.mk q.1 q.2 - z0b) ^ 2).re + (Sη z₀).im * ((Cx.mk q.1 q.2 - z0b) ^ 2).im) /
            ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq := by
        ext q; dsimp only [H']; rw [Cx.sub_re, Cx.div_re, Cx.div_re]
      rw [heq]
      exact (((hn1_re.mul hsq0_re).add (hn1_im.mul hsq0_im)).div hsq0_ns hsq0_ne).sub
        (((continuousOn_const.mul hsqb_re).add (continuousOn_const.mul hsqb_im)).div hsqb_ns hsqb_ne)
    · have heq : (fun q : ℝ × ℝ => (H' ⟨q.1, q.2⟩).im) = fun q =>
          ((Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).im * ((Cx.mk q.1 q.2 - z₀) ^ 2).re -
           (Sη' ⟨q.1, q.2⟩ * (Cx.mk q.1 q.2 - z₀) - (Sη ⟨q.1, q.2⟩ - Sη z₀)).re * ((Cx.mk q.1 q.2 - z₀) ^ 2).im) /
            ((Cx.mk q.1 q.2 - z₀) ^ 2).normSq -
          ((Sη z₀).im * ((Cx.mk q.1 q.2 - z0b) ^ 2).re - (Sη z₀).re * ((Cx.mk q.1 q.2 - z0b) ^ 2).im) /
            ((Cx.mk q.1 q.2 - z0b) ^ 2).normSq := by
        ext q; dsimp only [H']; rw [Cx.sub_im, Cx.div_im, Cx.div_im]
      rw [heq]
      exact (((hn1_im.mul hsq0_re).sub (hn1_re.mul hsq0_im)).div hsq0_ns hsq0_ne).sub
        (((continuousOn_const.mul hsqb_re).sub (continuousOn_const.mul hsqb_im)).div hsqb_ns hsqb_ne)
  -- Complex derivative of H off (z₀.re, z₀.im)
  have hH_deriv : ∀ x y : ℝ, 0 ≤ y → (x, y) ≠ (z₀.re, z₀.im) → HasCxDerivAt H (H' ⟨x, y⟩) ⟨x, y⟩ := by
    intro x y hy hne_pt
    have hne0 : Cx.mk x y - z₀ ≠ 0 := fun h0 => by
      have hmk : Cx.mk x y = z₀ := sub_eq_zero.mp h0
      exact hne_pt (Prod.ext (congrArg Cx.re hmk) (congrArg Cx.im hmk))
    have hneb : Cx.mk x y - z0b ≠ 0 := fun h0 => by
      have := congrArg Cx.im h0; dsimp only [z0b] at this; simp at this; linarith
    have hd_S : HasCxDerivAt (fun w => Sη w - Sη z₀) (Sη' ⟨x, y⟩) ⟨x, y⟩ := by
      have h1 := hasCxDerivAt_sub (hasCxDerivAt_shift (c := Cx.mk 0 η)
        (bulkS_hasCxDerivAt hp hp_sum hW_cont hW0 hW1 hφ hβ (by simp; linarith))) (hasCxDerivAt_const (Sη z₀) ⟨x, y⟩)
      simpa using h1
    have hd1 := hasCxDerivAt_div_sub hd_S hne0
    have hd2 := hasCxDerivAt_const_mul (Sη z₀) (hasCxDerivAt_inv_sub hneb)
    have hd_sum := hasCxDerivAt_add hd1 hd2
    intro ε hε
    obtain ⟨δ, hδ, hδp⟩ := hd_sum ε hε
    refine ⟨min δ ((Cx.mk x y - z₀).abs / 2), lt_min hδ (by positivity [Cx.abs_pos hne0]), fun w hw => ?_⟩
    have hw_ne : w ≠ z₀ := fun h0 => by
      rw [h0] at hw
      have h1 : (z₀ - Cx.mk x y).abs < (Cx.mk x y - z₀).abs / 2 := hw.trans_le (min_le_right _ _)
      rw [Cx.abs_sub_rev] at h1; linarith [Cx.abs_pos hne0]
    have hH_w : H w = (Sη w - Sη z₀) / (w - z₀) + Sη z₀ / (w - z0b) := by dsimp only [H]; exact if_neg hw_ne
    have hH_xy : H ⟨x, y⟩ = (Sη ⟨x, y⟩ - Sη z₀) / (Cx.mk x y - z₀) + Sη z₀ / (Cx.mk x y - z0b) := by
      dsimp only [H]; exact if_neg (sub_ne_zero.mp hne0)
    have hH'_eq : H' ⟨x, y⟩ = (Sη' ⟨x, y⟩ * (Cx.mk x y - z₀) - (Sη ⟨x, y⟩ - Sη z₀)) / (Cx.mk x y - z₀) ^ 2 +
        Sη z₀ * -((Cx.mk x y - z0b) ^ 2)⁻¹ := by dsimp only [H']; ring
    rw [hH_w, hH_xy, hH'_eq]
    exact hδp w (hw.trans_le (min_le_left _ _))
  -- Outer bound on H: |H w| ≤ (2 (1 + √φ) + 8 z₀.im |Sη z₀|) / R²
  set C₃ : ℝ := 2 * (1 + Real.sqrt φ) + 8 * z₀.im * (Sη z₀).abs
  have hH_bd : ∀ w : Cx, 0 ≤ w.im → ∀ R : ℝ, 2 * z₀.abs + 2 ≤ R → R ≤ w.abs → R ≤ (w + Cx.mk 0 η).abs →
      (H w).abs ≤ C₃ / R ^ 2 := by
    intro w hw R hR hwR hwηR
    have hRpos : 0 < R := by linarith [Cx.abs_nonneg z₀]
    have hd0 : R / 2 ≤ (w - z₀).abs := by linarith [Cx.abs_sub_abs_le w z₀]
    have hdb : R / 2 ≤ (w - z0b).abs := by
      have h1 := Cx.abs_sub_abs_le w z0b; rw [show z0b.abs = z₀.abs from Cx.abs_conj z₀] at h1; linarith
    have hw_ne0 : w - z₀ ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
    have hw_neb : w - z0b ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
    have hH_eq : H w = Sη w / (w - z₀) + Sη z₀ * (z0b - z₀) / ((w - z0b) * (w - z₀)) := by
      have h1 : H w = (Sη w - Sη z₀) / (w - z₀) + Sη z₀ / (w - z0b) := by
        dsimp only [H]; exact if_neg (sub_ne_zero.mp hw_ne0)
      rw [h1]; field_simp [hw_ne0, hw_neb]; ring
    rw [hH_eq]
    have htri := Cx.abs_add_le (Sη w / (w - z₀)) (Sη z₀ * (z0b - z₀) / ((w - z0b) * (w - z₀)))
    have hb1 : (Sη w / (w - z₀)).abs ≤ 2 * (1 + Real.sqrt φ) / R ^ 2 := by
      rw [Cx.abs_div]
      have hS := (htail_all.1 (w + Cx.mk 0 η) (by simp; linarith)).trans
        (div_le_div_of_nonneg_left (by positivity) hRpos hwηR)
      calc (Sη w).abs / (w - z₀).abs ≤ ((1 + Real.sqrt φ) / R) / (R / 2) :=
            div_le_div₀ (by positivity) hS (by positivity) hd0
        _ = 2 * (1 + Real.sqrt φ) / R ^ 2 := by field_simp [hRpos.ne']
    have hb2 : (Sη z₀ * (z0b - z₀) / ((w - z0b) * (w - z₀))).abs ≤ 8 * z₀.im * (Sη z₀).abs / R ^ 2 := by
      rw [Cx.abs_div, Cx.abs_mul, Cx.abs_mul]
      have hdiff_abs : (z0b - z₀).abs = 2 * z₀.im := by
        have heq : z0b - z₀ = Cx.mk 0 (-(2 * z₀.im)) := by dsimp only [z0b]; ext <;> (simp; try ring)
        rw [heq, Cx.abs, Cx.normSq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_add, neg_sq, Real.sqrt_sq (by linarith : 0 ≤ 2 * z₀.im)]
      rw [hdiff_abs]
      have hden : (R / 2) * (R / 2) ≤ (w - z0b).abs * (w - z₀).abs :=
        mul_le_mul hdb hd0 (by positivity) (Cx.abs_nonneg _)
      calc (Sη z₀).abs * (2 * z₀.im) / ((w - z0b).abs * (w - z₀).abs)
          ≤ (Sη z₀).abs * (2 * z₀.im) / ((R / 2) * (R / 2)) :=
            div_le_div_of_nonneg_left (mul_nonneg (Cx.abs_nonneg _) (by positivity)) (by positivity) hden
        _ = 8 * z₀.im * (Sη z₀).abs / R ^ 2 := by field_simp [hRpos.ne']; ring
    have hsum : 2 * (1 + Real.sqrt φ) / R ^ 2 + 8 * z₀.im * (Sη z₀).abs / R ^ 2 = C₃ / R ^ 2 := by
      dsimp only [C₃]; ring
    linarith
  have hrect := cauchy_rect_bottom_tendsto_zero_off_point (H := H) (H' := H') (x₀ := z₀.re) (y₀ := z₀.im)
    (R_min := 2 * z₀.abs + 2) (C_bd := C₃) hz₀ (by positivity [Cx.abs_nonneg (Sη z₀)])
    hHre hHim hH're_im.1 hH're_im.2 hH_deriv fun R hR => by
      have hR_ge : 2 * z₀.abs + 2 ≤ R := ((le_max_right 1 _).trans (le_max_left _ _)).trans hR
      have hR_pos : 0 < R := by linarith [Cx.abs_nonneg z₀]
      refine ⟨fun x _ => hH_bd ⟨x, R⟩ hR_pos.le R hR_ge
          ((show R ≤ |(Cx.mk x R).im| by simp [abs_of_pos hR_pos]).trans (Cx.abs_im_le _))
          ((show R ≤ |(Cx.mk x R + Cx.mk 0 η).im| by simp; rw [abs_of_pos (by linarith)]; linarith).trans (Cx.abs_im_le _)),
        fun y hy => hH_bd ⟨R, y⟩ hy.1 R hR_ge
          ((show R ≤ |(Cx.mk R y).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))
          ((show R ≤ |(Cx.mk R y + Cx.mk 0 η).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _)),
        fun y hy => hH_bd ⟨-R, y⟩ hy.1 R hR_ge
          ((show R ≤ |(Cx.mk (-R) y).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))
          ((show R ≤ |(Cx.mk (-R) y + Cx.mk 0 η).re| by simp [abs_of_pos hR_pos]).trans (Cx.abs_re_le _))⟩
  -- Bottom edge: H ⟨t, 0⟩ = S ⟨t, η⟩ / (t - z₀) - (Cx.mk 0 2 * Sη z₀) * (z₀.im / ((t - z₀.re)² + z₀.im²))
  have hcauchy_z0 := hasImpInt_cauchy_kernel z₀.re hz₀
  have hbot_decomp : ∀ t : ℝ, H ⟨t, 0⟩ =
      bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀) -
      (Cx.mk 0 2 * Sη z₀) * Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)) := fun t => by
    have ht_ne0 : Cx.mk t 0 - z₀ ≠ 0 := fun h0 => by have := congrArg Cx.im h0; simp at this; linarith
    have ht_neb : Cx.mk t 0 - z0b ≠ 0 := fun h0 => by
      have := congrArg Cx.im h0; dsimp only [z0b] at this; simp at this; linarith
    have hH_t : H ⟨t, 0⟩ = (Sη ⟨t, 0⟩ - Sη z₀) / (Cx.ofReal t - z₀) + Sη z₀ / (Cx.ofReal t - z0b) := by
      dsimp only [H]; exact if_neg (sub_ne_zero.mp ht_ne0)
    have hS_t : Sη ⟨t, 0⟩ = bulkS p W φ β ⟨t, η⟩ := by dsimp only [Sη]; congr 1; ext <;> simp
    have hprod : (Cx.ofReal t - z0b) * (Cx.ofReal t - z₀) = Cx.ofReal ((t - z₀.re) ^ 2 + z₀.im ^ 2) := by
      dsimp only [z0b]; ext <;> simp <;> ring
    have hdiff_z : z0b - z₀ = -Cx.mk 0 (2 * z₀.im) := by dsimp only [z0b]; ext <;> (simp; try ring)
    have hden_ne : Cx.ofReal ((t - z₀.re) ^ 2 + z₀.im ^ 2) ≠ 0 := fun h0 => by
      have := congrArg Cx.re h0; simp at this; nlinarith [sq_nonneg (t - z₀.re), sq_pos_of_pos hz₀]
    rw [hH_t, hS_t]
    have hstep : (bulkS p W φ β ⟨t, η⟩ - Sη z₀) / (Cx.ofReal t - z₀) + Sη z₀ / (Cx.ofReal t - z0b) =
        bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀) + Sη z₀ * (z0b - z₀) / ((Cx.ofReal t - z0b) * (Cx.ofReal t - z₀)) := by
      have h1 : Cx.ofReal t - z₀ ≠ 0 := ht_ne0
      have h2 : Cx.ofReal t - z0b ≠ 0 := ht_neb
      field_simp [h1, h2]; ring
    rw [hstep, hprod, hdiff_z, Cx.ofReal_div]
    have h2y : Cx.mk 0 (2 * z₀.im) = Cx.mk 0 2 * Cx.ofReal z₀.im := by ext <;> simp
    rw [h2y]; field_simp [hden_ne]; ring
  have hL_eq : L = (Cx.mk 0 2 * Sη z₀) * Cx.ofReal cauchyConst := by
    dsimp only [L, Sη]; ext <;> simp <;> ring
  have hR_split : ∀ R : ℝ, 0 < R →
      cRInt (-R) R (fun t => bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)) =
      cRInt (-R) R (fun t => H ⟨t, 0⟩) +
      (Cx.mk 0 2 * Sη z₀) * Cx.ofReal (rInt (-R) R (fun t => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))) := by
    intro R hR
    have hHint1 : RIntegrable (fun t => (H ⟨t, 0⟩).re) (-R) R :=
      rIntegrable_of_continuousOn (by linarith) (continuousOn_slice_zero hHre)
    have hHint2 : RIntegrable (fun t => (H ⟨t, 0⟩).im) (-R) R :=
      rIntegrable_of_continuousOn (by linarith) (continuousOn_slice_zero hHim)
    have hc_int := hcauchy_z0.1 R hR
    have hof1 : RIntegrable (fun t => (Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))).re) (-R) R := hc_int
    have hof2 : RIntegrable (fun t => (Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))).im) (-R) R :=
      ⟨0, by simpa only [Cx.ofReal_im, zero_mul] using hasRInt_const (0 : ℝ) (-R) R⟩
    have hcm := cRInt_const_mul (Cx.mk 0 2 * Sη z₀) hof1 hof2
    have hc_of : cRInt (-R) R (fun t => Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))) =
        Cx.ofReal (rInt (-R) R (fun t => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))) := by
      ext
      · rfl
      · exact rInt_eq_of_hasRInt (by simpa only [Cx.ofReal_im, zero_mul] using hasRInt_const (0 : ℝ) (-R) R)
    rw [hc_of] at hcm
    have hadd := cRInt_add hHint1 hHint2
      (rIntegrable_of_continuousOn (by linarith) (by
        have hc : Continuous (fun t : ℝ => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)) :=
          continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const) fun _ => ne_of_gt (by positivity)
        have heq : (fun t => ((Cx.mk 0 2 * Sη z₀) * Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))).re) =
            fun t => (Cx.mk 0 2 * Sη z₀).re * (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)) := by
          ext t; simp only [Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, mul_zero, sub_zero]
        rw [heq]; exact (continuous_const.mul hc).continuousOn))
      (rIntegrable_of_continuousOn (by linarith) (by
        have hc : Continuous (fun t : ℝ => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)) :=
          continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const) fun _ => ne_of_gt (by positivity)
        have heq : (fun t => ((Cx.mk 0 2 * Sη z₀) * Cx.ofReal (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2))).im) =
            fun t => (Cx.mk 0 2 * Sη z₀).im * (z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)) := by
          ext t; simp only [Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, mul_zero, zero_add]
        rw [heq]; exact (continuous_const.mul hc).continuousOn))
    rw [hcm] at hadd
    rw [← hadd]
    congr 1; funext t; rw [hbot_decomp t]; ring
  constructor
  · have hlim : Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).re +
        (Cx.mk 0 2 * Sη z₀).re * rInt (-R) R (fun t => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)))
        atTop (𝓝 (0 + (Cx.mk 0 2 * Sη z₀).re * cauchyConst)) :=
      hrect.1.add (hcauchy_z0.2.const_mul _)
    rw [zero_add] at hlim
    have hLre : L.re = (Cx.mk 0 2 * Sη z₀).re * cauchyConst := by rw [hL_eq]; simp
    rw [hLre]
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have := congrArg Cx.re (hR_split R hR)
    simpa using this.symm
  · have hlim : Tendsto (fun R : ℝ => (cRInt (-R) R (fun t => H ⟨t, 0⟩)).im +
        (Cx.mk 0 2 * Sη z₀).im * rInt (-R) R (fun t => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2)))
        atTop (𝓝 (0 + (Cx.mk 0 2 * Sη z₀).im * cauchyConst)) :=
      hrect.2.add (hcauchy_z0.2.const_mul _)
    rw [zero_add] at hlim
    have hLim : L.im = (Cx.mk 0 2 * Sη z₀).im * cauchyConst := by rw [hL_eq]; simp
    rw [hLim]
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have := congrArg Cx.im (hR_split R hR)
    simpa using this.symm

/-- Exact Cauchy representation for `F_η`: `(bulkLawApprox η).stieltjes z₀ = bulkS (z₀ + iη)` on `ℂ⁺`. -/
private lemma bulkLawApprox_stieltjes_eq {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (hη : 0 < η) {z₀ : Cx} (hz₀ : 0 < z₀.im) :
    (bulkLawApprox hp hp_sum hW_cont hW0 hW1 hφ hβ hη).stieltjes z₀ = bulkS p W φ β (z₀ + Cx.mk 0 η) := by
  let Fη := bulkLawApprox hp hp_sum hW_cont hW0 hW1 hφ hβ hη
  let pη : ℝ → ℝ := fun t => cauchyConst⁻¹ * (bulkS p W φ β ⟨t, η⟩).im
  -- Step 1: Subtract Rectangle 2 (conj) from Rectangle 3 and divide by 2 i * cauchyConst
  have h2 := bulkS_rect2_conj_zero hp hp_sum hW_cont hW0 hW1 hφ hβ hη hz₀
  have h3 := bulkS_rect3_limit hp hp_sum hW_cont hW0 hW1 hφ hβ hη hz₀
  have hcont_all := bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ
  have hS_cont : Continuous (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).re) ∧
      Continuous (fun t : ℝ => (bulkS p W φ β ⟨t, η⟩).im) :=
    ⟨continuous_slice_snd hη hcont_all.1, continuous_slice_snd hη hcont_all.2.1⟩
  have hpη_cont : Continuous pη := continuous_const.mul hS_cont.2
  have hinv_cont : Continuous (fun t : ℝ => ((Cx.ofReal t - z₀)⁻¹).re) ∧
      Continuous (fun t : ℝ => ((Cx.ofReal t - z₀)⁻¹).im) := by
    have hd : Continuous (fun t : ℝ => (t - z₀.re) ^ 2 + z₀.im ^ 2) :=
      ((continuous_id.sub continuous_const).pow 2).add continuous_const
    have hne : ∀ t : ℝ, (t - z₀.re) ^ 2 + z₀.im ^ 2 ≠ 0 := fun t => ne_of_gt (by positivity)
    constructor
    · have heq : (fun t : ℝ => ((Cx.ofReal t - z₀)⁻¹).re) = fun t => (t - z₀.re) / ((t - z₀.re) ^ 2 + z₀.im ^ 2) := by
        ext t; simp [Cx.inv_re, Cx.normSq]
      rw [heq]; exact (continuous_id.sub continuous_const).div hd hne
    · have heq : (fun t : ℝ => ((Cx.ofReal t - z₀)⁻¹).im) = fun t => z₀.im / ((t - z₀.re) ^ 2 + z₀.im ^ 2) := by
        ext t; simp [Cx.inv_im, Cx.normSq]
      rw [heq]; exact continuous_const.div hd hne
  have hS_div_int : ∀ R : ℝ, 0 < R →
      RIntegrable (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).re) (-R) R ∧
      RIntegrable (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).im) (-R) R ∧
      RIntegrable (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).re) (-R) R ∧
      RIntegrable (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).im) (-R) R := fun R hR => by
    have hc1 : Continuous (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).re) := by
      have heq : (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).re) = fun t =>
          (bulkS p W φ β ⟨t, η⟩).re * ((Cx.ofReal t - z₀)⁻¹).re - (bulkS p W φ β ⟨t, η⟩).im * ((Cx.ofReal t - z₀)⁻¹).im := by
        ext t; change (bulkS p W φ β ⟨t, η⟩ * (Cx.ofReal t - z₀)⁻¹).re = _; rfl
      rw [heq]; exact (hS_cont.1.mul hinv_cont.1).sub (hS_cont.2.mul hinv_cont.2)
    have hc2 : Continuous (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).im) := by
      have heq : (fun t => (bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)).im) = fun t =>
          (bulkS p W φ β ⟨t, η⟩).re * ((Cx.ofReal t - z₀)⁻¹).im + (bulkS p W φ β ⟨t, η⟩).im * ((Cx.ofReal t - z₀)⁻¹).re := by
        ext t; change (bulkS p W φ β ⟨t, η⟩ * (Cx.ofReal t - z₀)⁻¹).im = _; rfl
      rw [heq]; exact (hS_cont.1.mul hinv_cont.2).add (hS_cont.2.mul hinv_cont.1)
    have hc3 : Continuous (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).re) := by
      have heq : (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).re) = fun t =>
          (bulkS p W φ β ⟨t, η⟩).re * ((Cx.ofReal t - z₀)⁻¹).re - (-(bulkS p W φ β ⟨t, η⟩).im) * ((Cx.ofReal t - z₀)⁻¹).im := by
        ext t; change ((bulkS p W φ β ⟨t, η⟩).conj * (Cx.ofReal t - z₀)⁻¹).re = _; rfl
      rw [heq]; exact (hS_cont.1.mul hinv_cont.1).sub (hS_cont.2.neg.mul hinv_cont.2)
    have hc4 : Continuous (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).im) := by
      have heq : (fun t => ((bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)).im) = fun t =>
          (bulkS p W φ β ⟨t, η⟩).re * ((Cx.ofReal t - z₀)⁻¹).im + (-(bulkS p W φ β ⟨t, η⟩).im) * ((Cx.ofReal t - z₀)⁻¹).re := by
        ext t; change ((bulkS p W φ β ⟨t, η⟩).conj * (Cx.ofReal t - z₀)⁻¹).im = _; rfl
      rw [heq]; exact (hS_cont.1.mul hinv_cont.2).add (hS_cont.2.neg.mul hinv_cont.1)
    exact ⟨rIntegrable_of_continuousOn (by linarith) hc1.continuousOn,
      rIntegrable_of_continuousOn (by linarith) hc2.continuousOn,
      rIntegrable_of_continuousOn (by linarith) hc3.continuousOn,
      rIntegrable_of_continuousOn (by linarith) hc4.continuousOn⟩
  have hpη_lim : Tendsto (fun R : ℝ => rInt (-R) R (fun t => pη t * ((Cx.ofReal t - z₀)⁻¹).re))
        atTop (𝓝 (bulkS p W φ β (z₀ + Cx.mk 0 η)).re) ∧
      Tendsto (fun R : ℝ => rInt (-R) R (fun t => pη t * ((Cx.ofReal t - z₀)⁻¹).im))
        atTop (𝓝 (bulkS p W φ β (z₀ + Cx.mk 0 η)).im) := by
    have hdiff_id : ∀ R : ℝ, 0 < R →
        cRInt (-R) R (fun t => bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀)) -
        cRInt (-R) R (fun t => (bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀)) =
        Cx.mk 0 (2 * cauchyConst) * cRInt (-R) R (fun t => Cx.ofReal (pη t) * (Cx.ofReal t - z₀)⁻¹) := fun R hR => by
      have hi := hS_div_int R hR
      rw [← cRInt_sub hi.1 hi.2.1 hi.2.2.1 hi.2.2.2,
        ← cRInt_const_mul (Cx.mk 0 (2 * cauchyConst))
          (rIntegrable_of_continuousOn (by linarith) (by
            have heq : (fun t => (Cx.ofReal (pη t) * (Cx.ofReal t - z₀)⁻¹).re) = fun t => pη t * ((Cx.ofReal t - z₀)⁻¹).re := by ext t; simp
            rw [heq]; exact (hpη_cont.mul hinv_cont.1).continuousOn))
          (rIntegrable_of_continuousOn (by linarith) (by
            have heq : (fun t => (Cx.ofReal (pη t) * (Cx.ofReal t - z₀)⁻¹).im) = fun t => pη t * ((Cx.ofReal t - z₀)⁻¹).im := by ext t; simp
            rw [heq]; exact (hpη_cont.mul hinv_cont.2).continuousOn))]
      congr 1; funext t
      have hsub : bulkS p W φ β ⟨t, η⟩ / (Cx.ofReal t - z₀) - (bulkS p W φ β ⟨t, η⟩).conj / (Cx.ofReal t - z₀) =
          (bulkS p W φ β ⟨t, η⟩ - (bulkS p W φ β ⟨t, η⟩).conj) * (Cx.ofReal t - z₀)⁻¹ := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_mul]
      have hpair : bulkS p W φ β ⟨t, η⟩ - (bulkS p W φ β ⟨t, η⟩).conj =
          Cx.mk 0 (2 * cauchyConst) * Cx.ofReal (pη t) := by
        ext
        · simp [Cx.conj]
        · simp only [Cx.sub_im, Cx.conj_im, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, mul_zero, zero_add, sub_neg_eq_add, pη]
          field_simp [cauchyConst_pos.ne']; ring
      rw [hsub, ← mul_assoc, hpair]
    have hsub_re := h3.1.sub h2.1; rw [sub_zero] at hsub_re
    have hsub_im := h3.2.sub h2.2; rw [sub_zero] at hsub_im
    have h2c : 2 * cauchyConst ≠ 0 := by positivity [cauchyConst_pos]
    constructor
    · have hlim := hsub_im.const_mul (2 * cauchyConst)⁻¹
      have hval : (2 * cauchyConst)⁻¹ * (Cx.mk 0 (2 * cauchyConst) * bulkS p W φ β (z₀ + Cx.mk 0 η)).im =
          (bulkS p W φ β (z₀ + Cx.mk 0 η)).re := by
        simp only [Cx.mul_im, zero_mul, zero_add]
        rw [← mul_assoc, inv_mul_cancel₀ h2c, one_mul]
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hi := congrArg Cx.im (hdiff_id R hR)
      simp only [Cx.sub_im, Cx.mul_im, zero_mul, zero_add] at hi
      rw [hi, ← mul_assoc, inv_mul_cancel₀ h2c, one_mul]
      change rInt (-R) R (fun t => (Cx.ofReal (pη t) * (Cx.ofReal t - z₀)⁻¹).re) = _
      congr 1; ext t; simp
    · have hlim := (hsub_re.const_mul (-(2 * cauchyConst)⁻¹))
      have hval : -(2 * cauchyConst)⁻¹ * (Cx.mk 0 (2 * cauchyConst) * bulkS p W φ β (z₀ + Cx.mk 0 η)).re =
          (bulkS p W φ β (z₀ + Cx.mk 0 η)).im := by
        simp only [Cx.mul_re, zero_mul, zero_sub]
        rw [neg_mul, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ h2c, one_mul]
      rw [hval] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hr := congrArg Cx.re (hdiff_id R hR)
      simp only [Cx.sub_re, Cx.mul_re, zero_mul, zero_sub] at hr
      rw [hr, neg_mul, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ h2c, one_mul]
      change rInt (-R) R (fun t => (Cx.ofReal (pη t) * (Cx.ofReal t - z₀)⁻¹).im) = _
      congr 1; ext t; simp
  -- Step 2: FTC integration by parts on [-R, R] for Fη(t) * (t - z₀)⁻¹
  have hF_deriv : ∀ t : ℝ, HasDerivAt Fη.cdf (pη t) t := fun t => by
    dsimp only [Fη, bulkLawApprox, pη]
    exact hasDerivAt_const_mul_real cauchyConst⁻¹ ((bulkS_im_total_mass hp hp_sum hW_cont hW0 hW1 hφ hβ hη).2.2.2.1 t)
  have hF_cont : Continuous Fη.cdf := continuous_iff_continuousAt.mpr fun t => (hF_deriv t).continuousAt
  have hinv_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => ((Cx.ofReal s - z₀)⁻¹).re) (-(((Cx.ofReal t - z₀) ^ 2)⁻¹).re) t ∧
      HasDerivAt (fun s => ((Cx.ofReal s - z₀)⁻¹).im) (-(((Cx.ofReal t - z₀) ^ 2)⁻¹).im) t := fun t => by
    have hne : Cx.mk t 0 - z₀ ≠ 0 := fun h0 => by have := congrArg Cx.im h0; simp at this; linarith
    have hd := hasCxDerivAt_to_partial_x (hasCxDerivAt_inv_sub hne)
    exact ⟨by simpa [Cx.neg_re] using hd.1, by simpa [Cx.neg_im] using hd.2⟩
  have hinv2_cont : Continuous (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) ∧
      Continuous (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) := by
    have hd : Continuous (fun t : ℝ => ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2) :=
      (((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2
    have hne : ∀ t : ℝ, ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2 ≠ 0 := fun t => ne_of_gt (by positivity)
    constructor
    · have heq : (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) =
          fun t => ((t - z₀.re) ^ 2 - z₀.im ^ 2) / ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2 := funext fun t => (inv_sq_sub_re_im t z₀.re z₀.im).1
      rw [heq]; exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div hd hne
    · have heq : (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) =
          fun t => (2 * z₀.im * (t - z₀.re)) / ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2 := funext fun t => (inv_sq_sub_re_im t z₀.re z₀.im).2
      rw [heq]; exact (continuous_const.mul (continuous_id.sub continuous_const)).div hd hne
  have hibp_re : ∀ R : ℝ, 0 < R →
      rInt (-R) R (fun t => pη t * ((Cx.ofReal t - z₀)⁻¹).re) -
      rInt (-R) R (fun t => Fη.cdf t * (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) =
      Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).re - Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).re := fun R hR => by
    have hftc := hasRInt_of_hasDerivAt (by linarith : -R ≤ R)
      ((hpη_cont.mul hinv_cont.1).sub (hF_cont.mul hinv2_cont.1)).continuousOn
      (hF_cont.mul hinv_cont.1).continuousOn
      fun t _ => by
        have hmul := hasDerivAt_mul_real (hF_deriv t) (hinv_deriv t).1
        convert hmul using 1; ring
    have hsub := hasRInt_sub
      (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith : -R ≤ R) (hpη_cont.mul hinv_cont.1).continuousOn))
      (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith : -R ≤ R) (hF_cont.mul hinv2_cont.1).continuousOn))
    exact hasRInt_unique hsub hftc
  have hibp_im : ∀ R : ℝ, 0 < R →
      rInt (-R) R (fun t => pη t * ((Cx.ofReal t - z₀)⁻¹).im) -
      rInt (-R) R (fun t => Fη.cdf t * (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) =
      Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).im - Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).im := fun R hR => by
    have hftc := hasRInt_of_hasDerivAt (by linarith : -R ≤ R)
      ((hpη_cont.mul hinv_cont.2).sub (hF_cont.mul hinv2_cont.2)).continuousOn
      (hF_cont.mul hinv_cont.2).continuousOn
      fun t _ => by
        have hmul := hasDerivAt_mul_real (hF_deriv t) (hinv_deriv t).2
        convert hmul using 1; ring
    have hsub := hasRInt_sub
      (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith : -R ≤ R) (hpη_cont.mul hinv_cont.2).continuousOn))
      (hasRInt_rInt (rIntegrable_of_continuousOn (by linarith : -R ≤ R) (hF_cont.mul hinv2_cont.2).continuousOn))
    exact hasRInt_unique hsub hftc
  have hbd_zero : ∀ s : ℝ, s = 1 ∨ s = -1 →
      Tendsto (fun R : ℝ => (Cx.ofReal (s * R) - z₀)⁻¹.abs) atTop (𝓝 0) := fun s hs => by
    have hdom : Tendsto (fun R : ℝ => (2 : ℝ) * R⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max 2 (2 * z₀.abs + 2))] with R hR
    have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
    have hRz : 2 * z₀.abs + 2 ≤ R := (le_max_right _ _).trans hR
    have hsR : (Cx.ofReal (s * R)).abs = R := by
      rw [Cx.abs_ofReal, abs_mul, abs_of_pos (show 0 < R by linarith)]
      rcases hs with rfl | rfl <;> simp
    have hden : R / 2 ≤ (Cx.ofReal (s * R) - z₀).abs := by linarith [Cx.abs_sub_abs_le (Cx.ofReal (s * R)) z₀]
    rw [Real.norm_eq_abs, abs_of_nonneg (Cx.abs_nonneg _), Cx.abs_inv]
    calc ((Cx.ofReal (s * R) - z₀).abs)⁻¹ ≤ (R / 2)⁻¹ := inv_anti₀ (by positivity) hden
      _ = 2 * R⁻¹ := by field_simp [show R ≠ 0 by linarith]
  have hbdy_zero :
      Tendsto (fun R : ℝ => Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).re - Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).re) atTop (𝓝 0) ∧
      Tendsto (fun R : ℝ => Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).im - Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).im) atTop (𝓝 0) := by
    have hp1 := hbd_zero 1 (Or.inl rfl); simp only [one_mul] at hp1
    have hm1 := hbd_zero (-1) (Or.inr rfl); simp only [neg_one_mul] at hm1
    have hdom : Tendsto (fun R : ℝ => (Cx.ofReal R - z₀)⁻¹.abs + (Cx.ofReal (-R) - z₀)⁻¹.abs) atTop (𝓝 0) := by
      simpa using hp1.add hm1
    constructor <;> (refine squeeze_zero_norm' (Eventually.of_forall fun R => ?_) hdom; rw [Real.norm_eq_abs])
    · have h1 : |Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).re| ≤ (Cx.ofReal R - z₀)⁻¹.abs := by
        rw [abs_mul, abs_of_nonneg (Fη.cdf_nonneg R)]
        exact (mul_le_mul (Fη.cdf_le_one R) (Cx.abs_re_le _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have h2 : |Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).re| ≤ (Cx.ofReal (-R) - z₀)⁻¹.abs := by
        rw [abs_mul, abs_of_nonneg (Fη.cdf_nonneg (-R))]
        exact (mul_le_mul (Fη.cdf_le_one (-R)) (Cx.abs_re_le _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      linarith [abs_sub (Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).re) (Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).re)]
    · have h1 : |Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).im| ≤ (Cx.ofReal R - z₀)⁻¹.abs := by
        rw [abs_mul, abs_of_nonneg (Fη.cdf_nonneg R)]
        exact (mul_le_mul (Fη.cdf_le_one R) (Cx.abs_im_le _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have h2 : |Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).im| ≤ (Cx.ofReal (-R) - z₀)⁻¹.abs := by
        rw [abs_mul, abs_of_nonneg (Fη.cdf_nonneg (-R))]
        exact (mul_le_mul (Fη.cdf_le_one (-R)) (Cx.abs_im_le _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      linarith [abs_sub (Fη.cdf R * ((Cx.ofReal R - z₀)⁻¹).im) (Fη.cdf (-R) * ((Cx.ofReal (-R) - z₀)⁻¹).im)]
  have hst := Fη.stieltjes_integrable hz₀
  ext
  · have hlim := hpη_lim.1.sub hbdy_zero.1; rw [sub_zero] at hlim
    have hlim' : Tendsto (fun R : ℝ => rInt (-R) R (fun t => Fη.cdf t * (((Cx.ofReal t - z₀) ^ 2)⁻¹).re))
        atTop (𝓝 (bulkS p W φ β (z₀ + Cx.mk 0 η)).re) :=
      hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => by linarith [hibp_re R hR])
    exact tendsto_nhds_unique (hasImpInt_impInt hst.1.1).2 hlim'
  · have hlim := hpη_lim.2.sub hbdy_zero.2; rw [sub_zero] at hlim
    have hlim' : Tendsto (fun R : ℝ => rInt (-R) R (fun t => Fη.cdf t * (((Cx.ofReal t - z₀) ^ 2)⁻¹).im))
        atTop (𝓝 (bulkS p W φ β (z₀ + Cx.mk 0 η)).im) :=
      hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => by linarith [hibp_im R hR])
    exact tendsto_nhds_unique (hasImpInt_impInt hst.2.1).2 hlim'

/-! #### Helly Selection Theorem and Existence/Uniqueness of the Effective Bulk Law -/

private def pairNat (a b : ℕ) : ℕ := (a + b) * (a + b + 1) / 2 + b

private lemma pairNat_injective {a₁ b₁ a₂ b₂ : ℕ} (h : pairNat a₁ b₁ = pairNat a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    have hlt : ∀ s₁ s₂ c₁ c₂ : ℕ, s₁ < s₂ → c₁ ≤ s₁ →
        s₁ * (s₁ + 1) / 2 + c₁ < s₂ * (s₂ + 1) / 2 + c₂ := by
      intro s₁ s₂ c₁ c₂ hs hc
      have h1 : (s₁ + 1) * (s₁ + 2) ≤ s₂ * (s₂ + 1) := by nlinarith
      have h2 : s₁ * (s₁ + 1) + 2 * c₁ + 2 ≤ (s₁ + 1) * (s₁ + 2) := by nlinarith
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact absurd h (ne_of_lt (hlt (a₁ + b₁) (a₂ + b₂) b₁ b₂ h1 (Nat.le_add_left _ _)))
    · exact absurd h.symm (ne_of_lt (hlt (a₂ + b₂) (a₁ + b₁) b₂ b₁ h2 (Nat.le_add_left _ _)))
  dsimp only [pairNat] at h
  rw [hsum] at h
  omega

private def encodeRat (q : ℚ) : ℕ :=
  pairNat (if 0 ≤ q.num then 2 * q.num.toNat else 2 * (-q.num - 1).toNat + 1) q.den

private lemma encodeRat_injective {q₁ q₂ : ℚ} (h : encodeRat q₁ = encodeRat q₂) : q₁ = q₂ := by
  obtain ⟨ha, hb⟩ := pairNat_injective h
  have hnum : q₁.num = q₂.num := by
    split_ifs at ha with h1 h2 h2
    · omega
    · omega
    · omega
    · omega
  have hq1 := Rat.num_div_den q₁
  have hq2 := Rat.num_div_den q₂
  rw [← hq1, ← hq2, hnum, hb]

private noncomputable def enumRat (n : ℕ) : ℚ :=
  open Classical in
  if h : ∃ q : ℚ, encodeRat q = n then Classical.choose h else 0

private lemma enumRat_surjective (q : ℚ) : ∃ n : ℕ, enumRat n = q := by
  refine ⟨encodeRat q, ?_⟩
  classical
  have hex : ∃ r : ℚ, encodeRat r = encodeRat q := ⟨q, rfl⟩
  simp only [enumRat, dif_pos hex]
  exact encodeRat_injective (Classical.choose_spec hex)

/-- Cantor diagonal subsequence extraction on `ℚ` for sequences valued in `[0, 1]`. -/
private lemma exists_diag_subseq (u : ℕ → ℚ → ℝ) (hu : ∀ n q, u n q ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (σ : ℕ → ℕ) (G : ℚ → ℝ), StrictMono σ ∧
      ∀ q : ℚ, Tendsto (fun k => u (σ k) q) atTop (𝓝 (G q)) := by
  have hstep : ∀ (ψ : ℕ → ℕ) (m : ℕ), ∃ (L : ℝ) (τ : ℕ → ℕ),
      StrictMono τ ∧ Tendsto (fun k => u (ψ (τ k)) (enumRat m)) atTop (𝓝 L) := fun ψ m => by
    obtain ⟨L, _, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun k => u (ψ k) (enumRat m))
      fun k => hu (ψ k) (enumRat m)
    exact ⟨L, τ, hτ, hlim⟩
  let nextτ : (ℕ → ℕ) → ℕ → (ℕ → ℕ) := fun ψ m => Classical.choose (Classical.choose_spec (hstep ψ m))
  have hnext_mono : ∀ ψ m, StrictMono (nextτ ψ m) := fun ψ m =>
    (Classical.choose_spec (Classical.choose_spec (hstep ψ m))).1
  have hnext_lim : ∀ ψ m, Tendsto (fun k => u (ψ (nextτ ψ m k)) (enumRat m)) atTop
      (𝓝 (Classical.choose (hstep ψ m))) := fun ψ m =>
    (Classical.choose_spec (Classical.choose_spec (hstep ψ m))).2
  let subseq : ℕ → ℕ → ℕ := Nat.rec (nextτ id 0) (fun m prev => prev ∘ nextτ prev (m + 1))
  have hsub_mono : ∀ m, StrictMono (subseq m) := by
    intro m; induction m with
    | zero => exact hnext_mono id 0
    | succ m ih => exact ih.comp (hnext_mono (subseq m) (m + 1))
  have hsub_comp : ∀ m n, m ≤ n → ∃ τ : ℕ → ℕ, StrictMono τ ∧ subseq n = subseq m ∘ τ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step k _ ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      refine ⟨τ ∘ nextτ (subseq k) (k + 1), hτ.comp (hnext_mono (subseq k) (k + 1)), ?_⟩
      change subseq k ∘ nextτ (subseq k) (k + 1) = _
      rw [heq]; rfl
  let σ : ℕ → ℕ := fun k => subseq k k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k => by
    obtain ⟨τ, hτ, heq⟩ := hsub_comp k (k + 1) (Nat.le_succ k)
    change subseq k k < subseq (k + 1) (k + 1)
    rw [heq, Function.comp_apply]
    exact hsub_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k + 1)))
  have hconv_m : ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun k => u (σ k) (enumRat m)) atTop (𝓝 L) := by
    intro m
    let L : ℝ := match m with
      | 0 => Classical.choose (hstep id 0)
      | m' + 1 => Classical.choose (hstep (subseq m') (m' + 1))
    have hlim_m : Tendsto (fun j => u (subseq m j) (enumRat m)) atTop (𝓝 L) := by
      cases m with
      | zero => exact hnext_lim id 0
      | succ m' => exact hnext_lim (subseq m') (m' + 1)
    refine ⟨L, ?_⟩
    rw [Metric.tendsto_atTop] at hlim_m ⊢
    intro ε hε
    obtain ⟨J, hJ⟩ := hlim_m ε hε
    refine ⟨max m J, fun k hk => ?_⟩
    obtain ⟨τ, hτ, heq⟩ := hsub_comp m k ((le_max_left m J).trans hk)
    have hσk : σ k = subseq m (τ k) := by change subseq k k = _; rw [heq]; rfl
    rw [hσk]
    exact hJ (τ k) (((le_max_right m J).trans hk).trans (hτ.id_le k))
  have hconv_q : ∀ q : ℚ, ∃ L : ℝ, Tendsto (fun k => u (σ k) q) atTop (𝓝 L) := fun q => by
    obtain ⟨m, rfl⟩ := enumRat_surjective q
    exact hconv_m m
  exact ⟨σ, fun q => Classical.choose (hconv_q q), hσ_mono, fun q => Classical.choose_spec (hconv_q q)⟩

/-- Existence of a compactly supported `ProbLaw` whose Stieltjes transform equals `bulkS` on `ℂ⁺`. -/
private lemma exists_bulkLaw_of_weight {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β : ℝ} (hφ : 0 < φ) (hβ : 0 < β) :
    let R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
    ∃ F : ProbLaw, (∀ x : ℝ, x < -R₁ - 2 → x ∉ F.support) ∧
      (∀ x : ℝ, R₁ + 2 < x → x ∉ F.support) ∧
      (∀ z : Cx, 0 < z.im → F.stieltjes z = bulkS p W φ β z) := by
  intro R₁
  set C_tail : ℝ := 2 * (1 + Real.sqrt φ) ^ 2 / cauchyConst
  let η : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n => by dsimp only [η]; positivity
  let Fn : ℕ → ProbLaw := fun n => bulkLawApprox hp hp_sum hW_cont hW0 hW1 hφ hβ (hη_pos n)
  obtain ⟨σ, G, hσ_mono, hG_lim⟩ := exists_diag_subseq (fun n q => (Fn n).cdf (q : ℝ))
    fun n q => ⟨(Fn n).cdf_nonneg _, (Fn n).cdf_le_one _⟩
  have hη_zero : Tendsto (fun k => η (σ k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => ((σ k : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hσ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp h1
  have hG_01 : ∀ q : ℚ, 0 ≤ G q ∧ G q ≤ 1 := fun q =>
    ⟨ge_of_tendsto (hG_lim q) (Eventually.of_forall fun k => (Fn (σ k)).cdf_nonneg _),
     le_of_tendsto (hG_lim q) (Eventually.of_forall fun k => (Fn (σ k)).cdf_le_one _)⟩
  have hG_mono : Monotone G := fun q₁ q₂ h12 =>
    le_of_tendsto_of_tendsto (hG_lim q₁) (hG_lim q₂)
      (Eventually.of_forall fun k => (Fn (σ k)).mono (Rat.cast_le.mpr h12))
  have hG_left0 : ∀ q : ℚ, (q : ℝ) ≤ -R₁ → G q = 0 := fun q hq => by
    have hle : G q ≤ 0 := by
      have hdom : Tendsto (fun k => C_tail * η (σ k) / R₁) atTop (𝓝 0) := by
        simpa using (hη_zero.const_mul C_tail).div_const R₁
      refine le_of_tendsto_of_tendsto (hG_lim q) hdom (Eventually.of_forall fun k => ?_)
      exact ((Fn (σ k)).mono hq).trans
        ((bulkLawApprox_tails hp hp_sum hW_cont hW0 hW1 hφ hβ (hη_pos (σ k))).1 R₁ le_rfl)
    exact le_antisymm hle (hG_01 q).1
  have hG_right1 : ∀ q : ℚ, R₁ ≤ (q : ℝ) → G q = 1 := fun q hq => by
    have hge : 1 ≤ G q := by
      have hdom : Tendsto (fun k => 1 - C_tail * η (σ k) / R₁) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub ((hη_zero.const_mul C_tail).div_const R₁)
      refine le_of_tendsto_of_tendsto hdom (hG_lim q) (Eventually.of_forall fun k => ?_)
      have ht := (bulkLawApprox_tails hp hp_sum hW_cont hW0 hW1 hφ hβ (hη_pos (σ k))).2 R₁ le_rfl
      linarith [(Fn (σ k)).mono hq]
    exact le_antisymm (hG_01 q).2 hge
  -- Right-continuous limit CDF: F_cdf x = sInf {G q | x < q}
  let F_cdf : ℝ → ℝ := fun x => sInf {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = G q}
  have hS_ne : ∀ x : ℝ, {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = G q}.Nonempty := fun x => by
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact ⟨G q, q, hq, rfl⟩
  have hS_bdd : ∀ x : ℝ, BddBelow {y : ℝ | ∃ q : ℚ, x < (q : ℝ) ∧ y = G q} := fun _ =>
    ⟨0, fun _ hy => by rcases hy with ⟨q, _, rfl⟩; exact (hG_01 q).1⟩
  have hF_le_G : ∀ (x : ℝ) (q : ℚ), x < (q : ℝ) → F_cdf x ≤ G q := fun x q hq =>
    csInf_le (hS_bdd x) ⟨q, hq, rfl⟩
  have hG_le_F : ∀ (q : ℚ) (x : ℝ), (q : ℝ) < x → G q ≤ F_cdf x := fun q x hq =>
    le_csInf (hS_ne x) fun _ ⟨r, hr, hEq⟩ => by
      subst hEq; exact hG_mono (Rat.cast_lt.mp (hq.trans hr)).le
  have hF_0 : ∀ x : ℝ, 0 ≤ F_cdf x := fun x => le_csInf (hS_ne x) fun _ ⟨q, _, hEq⟩ => hEq ▸ (hG_01 q).1
  have hF_1 : ∀ x : ℝ, F_cdf x ≤ 1 := fun x => by
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact (hF_le_G x q hq).trans (hG_01 q).2
  have hF_mono : Monotone F_cdf := fun x y hxy =>
    le_csInf (hS_ne y) fun _ ⟨q, hq, hEq⟩ => hEq ▸ hF_le_G x q (lt_of_le_of_lt hxy hq)
  have hF_left0 : ∀ x : ℝ, x < -R₁ - 1 → F_cdf x = 0 := fun x hx => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < -R₁ by linarith)
    exact le_antisymm ((hF_le_G x q hq1).trans_eq (hG_left0 q hq2.le)) (hF_0 x)
  have hF_right1 : ∀ x : ℝ, R₁ + 1 < x → F_cdf x = 1 := fun x hx => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show R₁ < x by linarith)
    exact le_antisymm (hF_1 x) ((hG_right1 q hq1.le).symm.trans_le (hG_le_F q x hq2))
  let F : ProbLaw :=
    { cdf := F_cdf
      mono := hF_mono
      right_cont := fun x => by
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨y₀, ⟨q, hxq, rfl⟩, hy₀⟩ := exists_lt_of_csInf_lt (hS_ne x) (show F_cdf x < F_cdf x + ε by linarith)
        refine ⟨(q : ℝ) - x, sub_pos.mpr hxq, fun y hy hd => ?_⟩
        rw [Real.dist_eq] at hd ⊢
        have hxy : x ≤ y := Set.mem_Ici.mp hy
        have hyq : y < (q : ℝ) := by linarith [(abs_lt.mp hd).2]
        rw [abs_of_nonneg (sub_nonneg.mpr (hF_mono hxy))]
        linarith [hF_le_G y q hyq]
      tendsto_bot := tendsto_const_nhds.congr' ((eventually_lt_atBot (-R₁ - 1)).mono fun x hx => (hF_left0 x hx).symm)
      tendsto_top := tendsto_const_nhds.congr' ((eventually_gt_atTop (R₁ + 1)).mono fun x hx => (hF_right1 x hx).symm) }
  -- Compact support bounds
  have hsupp_lo : ∀ x : ℝ, x < -R₁ - 2 → x ∉ F.support := fun x hx =>
    F.not_mem_support_of_const_Icc (a := x - 1) (b := -R₁ - 3 / 2) ⟨by linarith, by linarith⟩
      (by change F_cdf (x - 1) = F_cdf (-R₁ - 3 / 2); rw [hF_left0 _ (by linarith), hF_left0 _ (by linarith)])
  have hsupp_hi : ∀ x : ℝ, R₁ + 2 < x → x ∉ F.support := fun x hx =>
    F.not_mem_support_of_const_Icc (a := R₁ + 3 / 2) (b := x + 1) ⟨by linarith, by linarith⟩
      (by change F_cdf (R₁ + 3 / 2) = F_cdf (x + 1); rw [hF_right1 _ (by linarith), hF_right1 _ (by linarith)])
  -- Rational-partition sandwich: for any continuous K with |K| ≤ M_K and |K t| ≤ 4 / t² for |t| ≥ R_K,
  -- impInt ((Fn (σ k)).cdf * K) → impInt (F.cdf * K)
  have hst_conv : ∀ (K : ℝ → ℝ) (M_K R_K : ℝ), Continuous K → 0 < M_K → 1 ≤ R_K →
      (∀ t, |K t| ≤ M_K) → (∀ t, R_K ≤ |t| → |K t| ≤ 4 / t ^ 2) →
      Tendsto (fun k => impInt (fun t => (Fn (σ k)).cdf t * K t)) atTop
        (𝓝 (impInt (fun t => F.cdf t * K t))) := by
    intro K M_K R_K hKc hMK hRK hKbd hKtail
    -- Helper: for any ProbLaw P and M ≥ R_K, |impInt (P.cdf * K) - rInt (-M) M (P.cdf * K)| ≤ 8 / M
    have htail_P : ∀ (P : ProbLaw) (M : ℝ), R_K ≤ M →
        |impInt (fun t => P.cdf t * K t) - rInt (-M) M (fun t => P.cdf t * K t)| ≤ 8 / M := by
      intro P M hM
      have hMpos : 0 < M := by linarith
      set M_all : ℝ := max 4 (M_K * R_K ^ 2)
      have hP_imp : ImpIntegrable (fun t => P.cdf t * K t) :=
        (impIntegrable_of_tail_inv_sq (M := M_all) (by positivity)
          (fun a b hab => rIntegrable_mono_mul_continuousOn hab (P.mono.monotoneOn _) hKc.continuousOn)
          (fun a c b hac hcb => rInt_add_adjacent_of_mono_mul_continuousOn hac hcb (P.mono.monotoneOn _) hKc.continuousOn)
          fun t ht => by
            rw [abs_mul, abs_of_nonneg (P.cdf_nonneg t)]
            have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
            by_cases hbig : R_K ≤ |t|
            · exact (mul_le_mul (P.cdf_le_one t) (hKtail t hbig) (abs_nonneg _) zero_le_one).trans
                (by rw [one_mul]; exact div_le_div_of_nonneg_right (le_max_left _ _) ht2.le)
            · push_neg at hbig
              have hsq : t ^ 2 ≤ R_K ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) hbig.le 2
              have h1 : |K t| ≤ (M_K * R_K ^ 2) / t ^ 2 := by rw [le_div_iff₀ ht2]; nlinarith [hKbd t]
              exact (mul_le_mul (P.cdf_le_one t) h1 (abs_nonneg _) zero_le_one).trans
                (by rw [one_mul]; exact div_le_div_of_nonneg_right (le_max_right _ _) ht2.le)).1
      have hR_bd : ∀ R : ℝ, M ≤ R →
          |rInt (-R) R (fun t => P.cdf t * K t) - rInt (-M) M (fun t => P.cdf t * K t)| ≤ 8 / M := fun R hR => by
        have hs1 := rInt_add_adjacent_of_mono_mul_continuousOn (a := -R) (c := -M) (b := M) (by linarith) (by linarith)
          (P.mono.monotoneOn _) hKc.continuousOn
        have hs2 := rInt_add_adjacent_of_mono_mul_continuousOn (a := -R) (c := M) (b := R) (by linarith) hR
          (P.mono.monotoneOn _) hKc.continuousOn
        have heq : rInt (-R) R (fun t => P.cdf t * K t) - rInt (-M) M (fun t => P.cdf t * K t) =
            rInt (-R) (-M) (fun t => P.cdf t * K t) + rInt M R (fun t => P.cdf t * K t) := by linarith
        rw [heq]
        have hinv := hasRInt_const_mul 4 (hasRInt_inv_sq hMpos hR)
        have hpos_seg : |rInt M R (fun t => P.cdf t * K t)| ≤ 4 / M := by
          have habs := abs_hasRInt_le_of_le hR
            (hasRInt_rInt (rIntegrable_mono_mul_continuousOn hR (P.mono.monotoneOn _) hKc.continuousOn)) hinv fun t ht => by
              rw [abs_mul, abs_of_nonneg (P.cdf_nonneg t)]
              have ht_big : R_K ≤ |t| := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
              have h1 := mul_le_mul (P.cdf_le_one t) (hKtail t ht_big) (abs_nonneg _) zero_le_one
              simpa [one_mul, div_eq_mul_inv] using h1
          have hsub : 4 * (M⁻¹ - R⁻¹) ≤ 4 / M := by rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (show 0 < R by linarith)]
          exact habs.trans hsub
        have hneg_seg : |rInt (-R) (-M) (fun t => P.cdf t * K t)| ≤ 4 / M := by
          have hneg := hasRInt_neg_arg (a := M) (b := R)
            (by simpa using hasRInt_rInt (rIntegrable_mono_mul_continuousOn (by linarith : -R ≤ -M) (P.mono.monotoneOn _) hKc.continuousOn))
          have habs := abs_hasRInt_le_of_le hR hneg hinv fun t ht => by
            rw [abs_mul, abs_of_nonneg (P.cdf_nonneg (-t))]
            have ht_big : R_K ≤ |-t| := by rw [abs_neg, abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
            have h1 := mul_le_mul (P.cdf_le_one (-t)) (hKtail (-t) ht_big) (abs_nonneg _) zero_le_one
            rw [neg_sq] at h1
            simpa [one_mul, div_eq_mul_inv] using h1
          have hsub : 4 * (M⁻¹ - R⁻¹) ≤ 4 / M := by rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (show 0 < R by linarith)]
          exact habs.trans hsub
        have h44 : 4 / M + 4 / M = 8 / M := by ring
        linarith [abs_add_le (rInt (-R) (-M) (fun t => P.cdf t * K t)) (rInt M R (fun t => P.cdf t * K t))]
      exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
        ((hasImpInt_impInt hP_imp).2.sub tendsto_const_nhds)) ((eventually_ge_atTop M).mono hR_bd)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt (max R_K (48 / ε + 1))
    have hM_ge_RK : R_K ≤ (M_nat : ℝ) := (le_max_left _ _).trans hM_nat.le
    have hM_pos : (0 : ℝ) < (M_nat : ℝ) := by linarith
    have h16_M : 16 / (M_nat : ℝ) < ε / 3 := by
      have h1 : 48 / ε < (M_nat : ℝ) := lt_of_lt_of_le (by linarith) ((le_max_right R_K _).trans hM_nat.le)
      have h2 : 48 < (M_nat : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      rw [div_lt_iff₀ hM_pos]; linarith
    obtain ⟨N_nat, hN_nat⟩ := exists_nat_gt (36 * (M_nat : ℝ) * M_K / ε + 1)
    have hN_pos : 0 < N_nat := by
      have : (1 : ℝ) < (N_nat : ℝ) := lt_of_le_of_lt (by linarith [show (0 : ℝ) ≤ 36 * (M_nat : ℝ) * M_K / ε by positivity]) hN_nat
      exact_mod_cast (by linarith : (0 : ℝ) < (N_nat : ℝ))
    have hN_rpos : (0 : ℝ) < (N_nat : ℝ) := Nat.cast_pos.mpr hN_pos
    set h : ℝ := 2 * (M_nat : ℝ) / (N_nat : ℝ)
    have hh_pos : 0 < h := by positivity
    have h3MK : 3 * M_K * h < ε / 6 := by
      have h1 : 36 * (M_nat : ℝ) * M_K / ε < (N_nat : ℝ) := by linarith
      have h2 : 36 * (M_nat : ℝ) * M_K < (N_nat : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      dsimp only [h]; rw [mul_div_assoc', div_lt_iff₀ hN_rpos]; linarith
    set δ : ℝ := ε / (12 * (2 * (M_nat : ℝ)) * M_K + 1)
    have hδ : 0 < δ := by positivity
    let grid : ℤ → ℚ := fun j => (-(M_nat : ℚ)) + (j : ℚ) * (2 * (M_nat : ℚ)) / (N_nat : ℚ)
    have hgrid_cast : ∀ j : ℤ, ((grid j : ℚ) : ℝ) = -(M_nat : ℝ) + (j : ℝ) * h := fun j => by
      dsimp only [grid, h]; push_cast; ring
    have hgrid_step : ∀ j : ℤ, ((grid (j + 1) : ℚ) : ℝ) - ((grid j : ℚ) : ℝ) = h := fun j => by
      rw [hgrid_cast, hgrid_cast]; push_cast; ring
    have hgrid_lt : ∀ j : ℤ, ((grid j : ℚ) : ℝ) < ((grid (j + 1) : ℚ) : ℝ) := fun j => by
      linarith [hgrid_step j]
    -- Uniformly converge at the N_nat + 3 grid points j = -1, 0, ..., N_nat + 1
    have hfin : ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ i : Fin (N_nat + 3),
        |(Fn (σ k)).cdf (grid ((i : ℤ) - 1) : ℝ) - G (grid ((i : ℤ) - 1))| < δ := by
      choose K_i hK_i using fun i : Fin (N_nat + 3) =>
        (Metric.tendsto_atTop.mp (hG_lim (grid ((i : ℤ) - 1)))) δ hδ
      refine ⟨Finset.univ.sup K_i, fun k hk i => ?_⟩
      simpa [Real.dist_eq] using hK_i i k ((Finset.le_sup (f := K_i) (Finset.mem_univ i)).trans hk)
    obtain ⟨K₀, hK₀⟩ := hfin
    refine ⟨K₀, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hFk_int : ∀ a b : ℝ, a ≤ b → RIntegrable (fun t => (Fn (σ k)).cdf t * K t) a b := fun a b hab =>
      rIntegrable_mono_mul_continuousOn hab ((Fn (σ k)).mono.monotoneOn _) hKc.continuousOn
    have hF_int : ∀ a b : ℝ, a ≤ b → RIntegrable (fun t => F.cdf t * K t) a b := fun a b hab =>
      rIntegrable_mono_mul_continuousOn hab (F.mono.monotoneOn _) hKc.continuousOn
    -- Per-cell bound on [grid j, grid (j + 1)] for 0 ≤ j < N_nat
    have hcell : ∀ j : ℕ, j < N_nat →
        |rInt (grid j : ℝ) (grid (j + 1 : ℤ) : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
         rInt (grid j : ℝ) (grid (j + 1 : ℤ) : ℝ) (fun t => F.cdf t * K t)| ≤
        M_K * h * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) := fun j hj => by
      have hab : (grid j : ℝ) ≤ (grid ((j : ℤ) + 1) : ℝ) := (hgrid_lt j).le
      have hsub := hasRInt_sub (hasRInt_rInt (hFk_int _ _ hab)) (hasRInt_rInt (hF_int _ _ hab))
      have hcongr : HasRInt (fun t => ((Fn (σ k)).cdf t - F.cdf t) * K t) (grid j : ℝ) (grid ((j : ℤ) + 1) : ℝ)
          (rInt (grid j : ℝ) (grid ((j : ℤ) + 1) : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
           rInt (grid j : ℝ) (grid ((j : ℤ) + 1) : ℝ) (fun t => F.cdf t * K t)) :=
        hasRInt_congr hab (fun t _ => by ring) hsub
      have hj_lo := hK₀ k hk ⟨j + 1, by omega⟩
      have hj_hi := hK₀ k hk ⟨j + 2, by omega⟩
      have hcast1 : (((⟨j + 1, by omega⟩ : Fin (N_nat + 3)) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
      have hcast2 : (((⟨j + 2, by omega⟩ : Fin (N_nat + 3)) : ℤ) - 1) = (j : ℤ) + 1 := by push_cast; ring
      rw [hcast1] at hj_lo; rw [hcast2] at hj_hi
      have hbound := abs_hasRInt_le_const hab hcongr fun t ht => by
        rw [abs_mul]
        have hFk_hi : (Fn (σ k)).cdf t ≤ G (grid ((j : ℤ) + 1)) + δ :=
          ((Fn (σ k)).mono ht.2).trans (by linarith [(abs_lt.mp hj_hi).2])
        have hFk_lo : G (grid j) - δ ≤ (Fn (σ k)).cdf t :=
          (show G (grid j) - δ ≤ (Fn (σ k)).cdf (grid j : ℝ) by linarith [(abs_lt.mp hj_lo).1]).trans ((Fn (σ k)).mono ht.1)
        have hgl : ((grid ((j : ℤ) - 1) : ℚ) : ℝ) < (grid j : ℝ) := by
          simpa [sub_add_cancel] using hgrid_lt ((j : ℤ) - 1)
        have hF_hi : F.cdf t ≤ G (grid ((j : ℤ) + 2)) :=
          hF_le_G t (grid ((j : ℤ) + 2)) (ht.2.trans_lt (hgrid_lt ((j : ℤ) + 1)))
        have hF_lo : G (grid ((j : ℤ) - 1)) ≤ F.cdf t :=
          hG_le_F (grid ((j : ℤ) - 1)) t (hgl.trans_le ht.1)
        have hGm1 : G (grid ((j : ℤ) - 1)) ≤ G (grid j) :=
          hG_mono (Rat.cast_le.mp hgl.le)
        have hGm2 : G (grid ((j : ℤ) + 1)) ≤ G (grid ((j : ℤ) + 2)) :=
          hG_mono (Rat.cast_le.mp (hgrid_lt ((j : ℤ) + 1)).le)
        have hdiff_bd : |(Fn (σ k)).cdf t - F.cdf t| ≤ G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ := by
          rw [abs_le]; constructor <;> linarith
        have hnn : 0 ≤ G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ := by
          have : G (grid ((j : ℤ) - 1)) ≤ G (grid ((j : ℤ) + 2)) :=
            hG_mono (Rat.cast_le.mp (by rw [hgrid_cast, hgrid_cast]; push_cast; nlinarith))
          linarith
        calc |(Fn (σ k)).cdf t - F.cdf t| * |K t|
            ≤ (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) * M_K :=
              mul_le_mul hdiff_bd (hKbd t) (abs_nonneg _) hnn
          _ = M_K * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) := mul_comm _ _
      rw [hgrid_step j] at hbound
      linarith [show M_K * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) * h =
          M_K * h * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) by ring]
    -- Sum cells over j = 0..N_nat-1 via induction
    have hsum_cells : ∀ m : ℕ, m ≤ N_nat →
        |rInt (-(M_nat : ℝ)) (grid m : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
         rInt (-(M_nat : ℝ)) (grid m : ℝ) (fun t => F.cdf t * K t)| ≤
        ∑ j ∈ Finset.range m, M_K * h * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) := by
      intro m hm; induction m with
      | zero =>
        have h0 : ((grid ((0 : ℕ) : ℤ) : ℚ) : ℝ) = -(M_nat : ℝ) := by rw [hgrid_cast]; simp
        have hrz : ∀ g : ℝ → ℝ, rInt (-(M_nat : ℝ)) (-(M_nat : ℝ)) g = 0 := fun g =>
          rInt_eq_of_hasRInt (by rw [HasRInt]; exact tendsto_const_nhds.congr fun n => by simp [riemannSum])
        rw [h0, hrz, hrz, sub_self, abs_zero, Finset.sum_range_zero]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have h0m : -(M_nat : ℝ) ≤ (grid m : ℝ) := by rw [hgrid_cast]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, hh_pos]
        have hm1 : (grid m : ℝ) ≤ (grid ((m : ℤ) + 1) : ℝ) := (hgrid_lt m).le
        have hcast : ((grid ((m + 1 : ℕ) : ℤ) : ℚ) : ℝ) = (grid ((m : ℤ) + 1) : ℝ) := by push_cast; rfl
        rw [hcast]
        have hs1 := rInt_add_adjacent_of_mono_mul_continuousOn h0m hm1 ((Fn (σ k)).mono.monotoneOn _) hKc.continuousOn
        have hs2 := rInt_add_adjacent_of_mono_mul_continuousOn h0m hm1 (F.mono.monotoneOn _) hKc.continuousOn
        have hrew : rInt (-(M_nat : ℝ)) (grid ((m : ℤ) + 1) : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
              rInt (-(M_nat : ℝ)) (grid ((m : ℤ) + 1) : ℝ) (fun t => F.cdf t * K t) =
            (rInt (-(M_nat : ℝ)) (grid m : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
              rInt (-(M_nat : ℝ)) (grid m : ℝ) (fun t => F.cdf t * K t)) +
            (rInt (grid m : ℝ) (grid ((m : ℤ) + 1) : ℝ) (fun t => (Fn (σ k)).cdf t * K t) -
              rInt (grid m : ℝ) (grid ((m : ℤ) + 1) : ℝ) (fun t => F.cdf t * K t)) := by linarith
        rw [hrew]
        exact (abs_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le hm)) (hcell m (Nat.lt_of_succ_le hm)))
    have hmid_bd := hsum_cells N_nat le_rfl
    have hgridN : ((grid N_nat : ℚ) : ℝ) = (M_nat : ℝ) := by
      rw [hgrid_cast]; push_cast; dsimp only [h]; field_simp [hN_rpos.ne']; ring
    rw [hgridN] at hmid_bd
    -- Telescope sum ∑_{j < N_nat} (G(j+2) - G(j-1)) ≤ 3
    have htele : ∑ j ∈ Finset.range N_nat, (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1))) ≤ 3 := by
      have hsplit : ∀ m : ℕ, ∑ j ∈ Finset.range m, (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1))) =
          (∑ j ∈ Finset.range m, (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) + 1)))) +
          (∑ j ∈ Finset.range m, (G (grid ((j : ℤ) + 1)) - G (grid (j : ℤ)))) +
          (∑ j ∈ Finset.range m, (G (grid (j : ℤ)) - G (grid ((j : ℤ) - 1)))) := fun m => by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hstep_sum : ∀ (c : ℤ) (m : ℕ),
          ∑ j ∈ Finset.range m, (G (grid ((j : ℤ) + c + 1)) - G (grid ((j : ℤ) + c))) =
          G (grid ((m : ℤ) + c)) - G (grid c) := by
        intro c m; induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      have h1 : ∑ j ∈ Finset.range N_nat, (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) + 1))) =
          G (grid ((N_nat : ℤ) + 1)) - G (grid 1) := by
        simpa [add_assoc] using hstep_sum 1 N_nat
      have h2 : ∑ j ∈ Finset.range N_nat, (G (grid ((j : ℤ) + 1)) - G (grid (j : ℤ))) =
          G (grid (N_nat : ℤ)) - G (grid 0) := by
        simpa using hstep_sum 0 N_nat
      have h3 : ∑ j ∈ Finset.range N_nat, (G (grid (j : ℤ)) - G (grid ((j : ℤ) - 1))) =
          G (grid ((N_nat : ℤ) - 1)) - G (grid (-1)) := by
        have hstep3 := hstep_sum (-1) N_nat
        have heq_l : ∑ j ∈ Finset.range N_nat, (G (grid (j : ℤ)) - G (grid ((j : ℤ) - 1))) =
            ∑ j ∈ Finset.range N_nat, (G (grid ((j : ℤ) + -1 + 1)) - G (grid ((j : ℤ) + -1))) :=
          Finset.sum_congr rfl fun j _ => by
            rw [show (j : ℤ) + -1 + 1 = (j : ℤ) by ring, show (j : ℤ) + -1 = (j : ℤ) - 1 by ring]
        have heq_r : G (grid ((N_nat : ℤ) - 1)) = G (grid ((N_nat : ℤ) + -1)) := by congr 2
        rw [heq_l, heq_r]; exact hstep3
      rw [hsplit N_nat, h1, h2, h3]
      linarith [(hG_01 (grid ((N_nat : ℤ) + 1))).2, (hG_01 (grid (N_nat : ℤ))).2,
        (hG_01 (grid ((N_nat : ℤ) - 1))).2, (hG_01 (grid 1)).1, (hG_01 (grid 0)).1, (hG_01 (grid (-1))).1]
    have hsum_le : ∑ j ∈ Finset.range N_nat, M_K * h * (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)) + δ) ≤
        3 * M_K * h + (2 * (M_nat : ℝ)) * M_K * δ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hNh : (N_nat : ℝ) * h = 2 * (M_nat : ℝ) := by dsimp only [h]; field_simp [hN_rpos.ne']
      calc M_K * h * ((∑ j ∈ Finset.range N_nat, (G (grid ((j : ℤ) + 2)) - G (grid ((j : ℤ) - 1)))) + (N_nat : ℝ) * δ)
          ≤ M_K * h * (3 + (N_nat : ℝ) * δ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 3 * M_K * h + ((N_nat : ℝ) * h) * M_K * δ := by ring
        _ = 3 * M_K * h + (2 * (M_nat : ℝ)) * M_K * δ := by rw [hNh]
    have hδ_term : (2 * (M_nat : ℝ)) * M_K * δ < ε / 6 := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have hpos_m : 0 ≤ (2 * (M_nat : ℝ)) * M_K := by positivity
      nlinarith [hε, hpos_m]
    have ht1 := htail_P (Fn (σ k)) M_nat hM_ge_RK
    have ht2 := htail_P F M_nat hM_ge_RK
    have htri : |impInt (fun t => (Fn (σ k)).cdf t * K t) - impInt (fun t => F.cdf t * K t)| ≤
        |impInt (fun t => (Fn (σ k)).cdf t * K t) - rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t)| +
        |rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t) - rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)| +
        |impInt (fun t => F.cdf t * K t) - rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)| := by
      have hrew : impInt (fun t => (Fn (σ k)).cdf t * K t) - impInt (fun t => F.cdf t * K t) =
          (impInt (fun t => (Fn (σ k)).cdf t * K t) - rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t)) +
          (rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t) - rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)) +
          -(impInt (fun t => F.cdf t * K t) - rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)) := by ring
      rw [hrew]
      have a1 := abs_add_le
        ((impInt (fun t => (Fn (σ k)).cdf t * K t) - rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t)) +
         (rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t) - rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)))
        (-(impInt (fun t => F.cdf t * K t) - rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t)))
      have a2 := abs_add_le
        (impInt (fun t => (Fn (σ k)).cdf t * K t) - rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t))
        (rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => (Fn (σ k)).cdf t * K t) - rInt (-(M_nat : ℝ)) (M_nat : ℝ) (fun t => F.cdf t * K t))
      rw [abs_neg] at a1; linarith
    have h88 : 8 / (M_nat : ℝ) + 8 / (M_nat : ℝ) = 16 / (M_nat : ℝ) := by ring
    linarith
  -- Identify F.stieltjes z₀ = bulkS z₀ for all z₀ with 0 < z₀.im
  refine ⟨F, hsupp_lo, hsupp_hi, fun z₀ hz₀ => ?_⟩
  have hcont_all := bulkS_and_deriv_continuousOn hp hp_sum hW_cont hW0 hW1 hφ hβ
  have hS_lim_re : Tendsto (fun k => ((Fn (σ k)).stieltjes z₀).re) atTop (𝓝 (bulkS p W φ β z₀).re) := by
    have hpt : Tendsto (fun k => (z₀.re, z₀.im + η (σ k))) atTop (𝓝 (z₀.re, z₀.im)) := by
      have h2 : Tendsto (fun k => z₀.im + η (σ k)) atTop (𝓝 (z₀.im + 0)) := tendsto_const_nhds.add hη_zero
      rw [add_zero] at h2
      exact tendsto_const_nhds.prodMk_nhds h2
    have hc := (hcont_all.1.continuousAt (IsOpen.mem_nhds (isOpen_lt continuous_const continuous_snd) hz₀)).tendsto.comp hpt
    refine hc.congr fun k => ?_
    rw [bulkLawApprox_stieltjes_eq hp hp_sum hW_cont hW0 hW1 hφ hβ (hη_pos (σ k)) hz₀]
    have hpt_eq : Cx.mk z₀.re (z₀.im + η (σ k)) = z₀ + Cx.mk 0 (η (σ k)) := by ext <;> simp
    change (bulkS p W φ β (Cx.mk z₀.re (z₀.im + η (σ k)))).re = _
    rw [hpt_eq]
  have hS_lim_im : Tendsto (fun k => ((Fn (σ k)).stieltjes z₀).im) atTop (𝓝 (bulkS p W φ β z₀).im) := by
    have hpt : Tendsto (fun k => (z₀.re, z₀.im + η (σ k))) atTop (𝓝 (z₀.re, z₀.im)) := by
      have h2 : Tendsto (fun k => z₀.im + η (σ k)) atTop (𝓝 (z₀.im + 0)) := tendsto_const_nhds.add hη_zero
      rw [add_zero] at h2
      exact tendsto_const_nhds.prodMk_nhds h2
    have hc := (hcont_all.2.1.continuousAt (IsOpen.mem_nhds (isOpen_lt continuous_const continuous_snd) hz₀)).tendsto.comp hpt
    refine hc.congr fun k => ?_
    rw [bulkLawApprox_stieltjes_eq hp hp_sum hW_cont hW0 hW1 hφ hβ (hη_pos (σ k)) hz₀]
    have hpt_eq : Cx.mk z₀.re (z₀.im + η (σ k)) = z₀ + Cx.mk 0 (η (σ k)) := by ext <;> simp
    change (bulkS p W φ β (Cx.mk z₀.re (z₀.im + η (σ k)))).im = _
    rw [hpt_eq]
  have hker_abs : ∀ t : ℝ, (((Cx.ofReal t - z₀) ^ 2)⁻¹).abs = ((t - z₀.re) ^ 2 + z₀.im ^ 2)⁻¹ := fun t => by
    rw [Cx.abs_inv, sq, Cx.abs_mul, ← sq, Cx.abs_sq]; unfold Cx.normSq; simp
  have hker_bd : ∀ t : ℝ, (((Cx.ofReal t - z₀) ^ 2)⁻¹).abs ≤ (z₀.im ^ 2)⁻¹ := fun t => by
    rw [hker_abs t]; exact inv_anti₀ (sq_pos_of_pos hz₀) (by linarith [sq_nonneg (t - z₀.re)])
  set R_K : ℝ := max 1 (2 * |z₀.re| + 1)
  have hker_tail : ∀ t : ℝ, R_K ≤ |t| → (((Cx.ofReal t - z₀) ^ 2)⁻¹).abs ≤ 4 / t ^ 2 := fun t ht => by
    rw [hker_abs t]
    have htx : |t| / 2 ≤ |t - z₀.re| := by
      have h1 : 2 * |z₀.re| + 1 ≤ |t| := (le_max_right 1 _).trans ht
      linarith [abs_sub_abs_le_abs_sub t z₀.re]
    have hsq : t ^ 2 / 4 ≤ (t - z₀.re) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) htx 2
      rw [div_pow, sq_abs, sq_abs] at h1; linarith
    have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity [show (1 : ℝ) ≤ |t| from (le_max_left _ _).trans ht]
    calc ((t - z₀.re) ^ 2 + z₀.im ^ 2)⁻¹ ≤ (t ^ 2 / 4)⁻¹ := inv_anti₀ (by positivity) (by linarith [sq_nonneg z₀.im])
      _ = 4 / t ^ 2 := by field_simp [ht2.ne']
  have hcre : Continuous (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) := by
    have heq : (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) =
        fun t => ((t - z₀.re) ^ 2 - z₀.im ^ 2) / ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2 := funext fun t => (inv_sq_sub_re_im t z₀.re z₀.im).1
    rw [heq]
    exact (((continuous_id.sub continuous_const).pow 2).sub continuous_const).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2) fun _ => ne_of_gt (by positivity)
  have hcim : Continuous (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) := by
    have heq : (fun t : ℝ => (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) =
        fun t => (2 * z₀.im * (t - z₀.re)) / ((t - z₀.re) ^ 2 + z₀.im ^ 2) ^ 2 := funext fun t => (inv_sq_sub_re_im t z₀.re z₀.im).2
    rw [heq]
    exact (continuous_const.mul (continuous_id.sub continuous_const)).div
      ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2) fun _ => ne_of_gt (by positivity)
  have hF_lim_re := hst_conv (fun t => (((Cx.ofReal t - z₀) ^ 2)⁻¹).re) (z₀.im ^ 2)⁻¹ R_K hcre
    (inv_pos.mpr (sq_pos_of_pos hz₀)) (le_max_left _ _)
    (fun t => (Cx.abs_re_le _).trans (hker_bd t)) (fun t ht => (Cx.abs_re_le _).trans (hker_tail t ht))
  have hF_lim_im := hst_conv (fun t => (((Cx.ofReal t - z₀) ^ 2)⁻¹).im) (z₀.im ^ 2)⁻¹ R_K hcim
    (inv_pos.mpr (sq_pos_of_pos hz₀)) (le_max_left _ _)
    (fun t => (Cx.abs_im_le _).trans (hker_bd t)) (fun t ht => (Cx.abs_im_le _).trans (hker_tail t ht))
  ext
  · exact tendsto_nhds_unique hF_lim_re hS_lim_re
  · exact tendsto_nhds_unique hF_lim_im hS_lim_im

private lemma cmixExpect_eq_sum {C k : ℕ} (p : Fin k → ℝ) (F : Fin k → (Fin (C + k) → ℝ) → Cx) :
    cmixExpect p F = ∑ b : Fin k, Cx.ofReal (p b) *
      ⟨gaussExpect (C + k) (fun g => (F b g).re), gaussExpect (C + k) (fun g => (F b g).im)⟩ := by
  ext
  · simp only [cmixExpect, mixExpect, Cx.sum_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul, sub_zero]
  · simp only [cmixExpect, mixExpect, Cx.sum_im, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, zero_mul, add_zero]

/-- Existence and uniqueness of the effective bulk probability law `ν_M(β, G)` solving
the verbatim fixed-point Stieltjes equation on `ℂ⁺`. -/
theorem existsUnique_effectiveBulkLaw {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β) :
    ∃! ν : ProbLaw, IsEffectiveBulkLaw M p c α φ β G ν := by
  let W := fWeight M c α G β
  have hWc : ∀ b, Continuous (W b) := continuous_fWeight M c α G β
  have hW0 : ∀ b g, 0 ≤ W b g := fWeight_nonneg M c α G β
  have hW1 : ∀ b g, W b g ≤ 1 := fWeight_le_one M c α G β
  obtain ⟨ν, _, _, hν_st⟩ := exists_bulkLaw_of_weight hp hp_sum hWc hW0 hW1 hφ hβ
  refine ⟨ν, fun z hz => ?_, fun μ hμ => ?_⟩
  · rw [hν_st z hz]
    simpa only [cmixExpect_eq_sum] using (bulkS_spec hp hp_sum hWc hW0 hW1 hφ hβ hz).2
  · refine ProbLaw.eq_of_stieltjes_eq fun z hz => ?_
    rw [hν_st z hz]
    have hμ_im : 0 < (μ.stieltjes z).im := μ.stieltjes_im_pos hz
    have hμ_cmix : 1 + z * μ.stieltjes z = Cx.ofReal φ *
        cmixExpect p (fun b g => (μ.stieltjes z * Cx.ofReal (W b g)) /
          (Cx.ofReal (β * φ) + μ.stieltjes z * Cx.ofReal (W b g))) := by
      simpa only [cmixExpect_eq_sum] using hμ z hz
    have hfix := (bulkEq_iff_bulkPhi hWc hW0 hW1 hφ hβ z hμ_im).mp hμ_cmix
    have hτ_im : 0 < (-(μ.stieltjes z)⁻¹).im := by
      rw [Cx.neg_im, Cx.inv_im, neg_div, neg_neg]
      exact div_pos hμ_im (Cx.normSq_pos fun h0 => by rw [h0, Cx.zero_im] at hμ_im; linarith)
    have huniq := (existsUnique_bulkTau hp hp_sum hWc hW0 hW1 hφ hβ hz).unique
      ⟨hτ_im, hfix⟩ (bulkTau_spec hp hp_sum hWc hW0 hW1 hφ hβ hz)
    have hinv : μ.stieltjes z = -(-(μ.stieltjes z)⁻¹)⁻¹ := by rw [inv_neg, inv_inv, neg_neg]
    rw [hinv, huniq]; rfl

/-- The unique effective bulk law `ν_M(β, G)` when `p` is a probability vector and `φ, β > 0`. -/
noncomputable def effectiveBulkLaw {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β) : ProbLaw :=
  Classical.choose (existsUnique_effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ)

lemma effectiveBulkLaw_isEffectiveBulkLaw {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β) :
    IsEffectiveBulkLaw M p c α φ β G (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ) :=
  (Classical.choose_spec (existsUnique_effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ)).1

lemma effectiveBulkLaw_eq_of_isEffectiveBulkLaw {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    {ν : ProbLaw} (hν : IsEffectiveBulkLaw M p c α φ β G ν) :
    ν = effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ :=
  (Classical.choose_spec (existsUnique_effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ)).2 ν hν

lemma effectiveBulkLaw_stieltjes_eq {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    {z : Cx} (hz : 0 < z.im) :
    (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjes z =
      bulkS p (fWeight M c α G β) φ β z := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  obtain ⟨ν, _, _, hν_st⟩ := exists_bulkLaw_of_weight hp hp_sum hWc hW0 hW1 hφ hβ
  have hν_eff : IsEffectiveBulkLaw M p c α φ β G ν := fun w hw => by
    rw [hν_st w hw]; simpa only [cmixExpect_eq_sum] using (bulkS_spec hp hp_sum hWc hW0 hW1 hφ hβ hw).2
  rw [← effectiveBulkLaw_eq_of_isEffectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ hν_eff]
  exact hν_st z hz

lemma effectiveBulkLaw_support_bounded {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β) :
    BddAbove (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support ∧
    BddBelow (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  obtain ⟨ν, hlo, hhi, hν_st⟩ := exists_bulkLaw_of_weight hp hp_sum hWc hW0 hW1 hφ hβ
  have hν_eff : IsEffectiveBulkLaw M p c α φ β G ν := fun w hw => by
    rw [hν_st w hw]; simpa only [cmixExpect_eq_sum] using (bulkS_spec hp hp_sum hWc hW0 hW1 hφ hβ hw).2
  rw [← effectiveBulkLaw_eq_of_isEffectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ hν_eff]
  set R₁ : ℝ := max 2 (2 * (1 + Real.sqrt φ) * (1 + Real.sqrt (2 * φ)) / (β * φ) + 1)
  refine ⟨⟨R₁ + 2, fun x hx => ?_⟩, ⟨-R₁ - 2, fun x hx => ?_⟩⟩
  · by_contra hgt; push_neg at hgt; exact hhi x hgt hx
  · by_contra hlt; push_neg at hlt; exact hlo x hlt hx

/-- Effective right-outlier set `O_M(β, G)` using the unique effective bulk law `ν_M(β, G)`. -/
def effectiveRightOutliers {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β) : Set ℝ :=
  effectiveRightOutliersOf M p c α φ β G (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ)

/-! ### 7.4 Real-Axis Spectral Edge, Branch Identification, IVT Upper Bound, and Determinant Factorization -/

/-- Real-axis bulk branch parametrization `z₀(t) = (β φ t)⁻¹ + β⁻¹ E[W / (1 - t W)]`. -/
noncomputable def zZero {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ β t : ℝ) : ℝ :=
  (β * φ * t)⁻¹ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t * W b g))

/-- Bulk-edge stability diagnostic `B(t) = φ E[(t W / (1 - t W))²]`. -/
noncomputable def bFunc {C k : ℕ} (p : Fin k → ℝ) (W : Fin k → (Fin (C + k) → ℝ) → ℝ)
    (φ t : ℝ) : ℝ :=
  φ * mixExpect p (fun b g => (t * W b g / (1 - t * W b g)) ^ 2)

/-- Effective outlier kernel matrix `Δ^M(t) ∈ ℝ^{(C+k)×(C+k)}` appearing in
`det(z I_q - F^M(z, G)) = (β φ t)^{-q} det(I_q - φ t Δ^M(t))`. -/
noncomputable def deltaMatrix {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) (β t : ℝ) :
    Matrix (Fin (C + k)) (Fin (C + k)) ℝ :=
  fun i j =>
    mixExpect p (fun b g =>
      let fb := fWeight M c α G β b g
      (fb / (1 - t * fb)) *
        (g i * g j - (if i = j then (1 : ℝ) else 0) +
          Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
          β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)))

private lemma polyGrowth_real_weight_ratio {C k : ℕ} {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {t c : ℝ} (hc : c < 1) (htW : ∀ b g, t * W b g ≤ c) (b : Fin k) :
    PolyGrowth (C + k) (fun g => W b g / (1 - t * W b g)) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  have hcont : Continuous (fun g => W b g / (1 - t * W b g)) :=
    (hW_cont b).div (continuous_const.sub (continuous_const.mul (hW_cont b))) fun g =>
      ne_of_gt (by linarith [htW b g])
  refine polyGrowth_of_bounded (M := (1 - c)⁻¹) hcont (by positivity) fun g => ?_
  have hden : 1 - c ≤ 1 - t * W b g := by linarith [htW b g]
  rw [abs_of_nonneg (div_nonneg (hW0 b g) (by linarith))]
  calc W b g / (1 - t * W b g) ≤ 1 / (1 - c) := div_le_div₀ zero_le_one (hW1 b g) h1c hden
    _ = (1 - c)⁻¹ := one_div _

private lemma polyGrowth_real_bTerm {C k : ℕ} {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {t c : ℝ} (_ht : 0 ≤ t) (hc : c < 1) (htW : ∀ b g, t * W b g ≤ c) (b : Fin k) :
    PolyGrowth (C + k) (fun g => t * W b g / (1 - t * W b g)) := by
  have h1 := polyGrowth_const_mul t (polyGrowth_real_weight_ratio hW_cont hW0 hW1 hc htW b)
  convert h1 using 1; ext g; ring

/-- Exact difference identity for `zZero(t₁) - zZero(t₂)`. -/
lemma zZero_diff_formula {C k : ℕ} {p : Fin k → ℝ} {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β t₁ t₂ c : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hc : c < 1) (h1 : ∀ b g, t₁ * W b g ≤ c) (h2 : ∀ b g, t₂ * W b g ≤ c) :
    zZero p W φ β t₁ - zZero p W φ β t₂ =
      ((t₂ - t₁) / (β * φ * t₁ * t₂)) *
        (1 - φ * mixExpect p (fun b g => (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g)))) := by
  have hpg1 := polyGrowth_real_weight_ratio hW_cont hW0 hW1 hc h1
  have hpg2 := polyGrowth_real_weight_ratio hW_cont hW0 hW1 hc h2
  have hpg_prod : ∀ b, PolyGrowth (C + k) (fun g =>
      (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g))) := fun b =>
    polyGrowth_mul (polyGrowth_real_bTerm hW_cont hW0 hW1 ht₁.le hc h1 b)
      (polyGrowth_real_bTerm hW_cont hW0 hW1 ht₂.le hc h2 b)
  have hsub : mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) -
      mixExpect p (fun b g => W b g / (1 - t₂ * W b g)) =
      (t₁ - t₂) / (t₁ * t₂) * mixExpect p (fun b g => (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g))) := by
    rw [← mixExpect_sub hpg1 hpg2, ← mixExpect_const_mul _ hpg_prod]
    refine mixExpect_congr fun b g => ?_
    have hd1 : 1 - t₁ * W b g ≠ 0 := ne_of_gt (by linarith [h1 b g])
    have hd2 : 1 - t₂ * W b g ≠ 0 := ne_of_gt (by linarith [h2 b g])
    rw [div_sub_div _ _ hd1 hd2, div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero (mul_ne_zero ht₁.ne' ht₂.ne') (mul_ne_zero hd1 hd2))]
    ring
  unfold zZero
  have hrew : (β * φ * t₁)⁻¹ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) -
      ((β * φ * t₂)⁻¹ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t₂ * W b g))) =
      ((β * φ * t₁)⁻¹ - (β * φ * t₂)⁻¹) +
      β⁻¹ * (mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) -
        mixExpect p (fun b g => W b g / (1 - t₂ * W b g))) := by ring
  rw [hrew, hsub]
  field_simp [hβ.ne', hφ.ne', ht₁.ne', ht₂.ne']; ring

/-- Monotonicity of `bFunc` on `[0, t₂]` whenever `t₂ * W ≤ c < 1`. -/
lemma bFunc_mono {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ t₁ t₂ c : ℝ} (hφ : 0 < φ) (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (hc : c < 1)
    (h2 : ∀ b g, t₂ * W b g ≤ c) :
    bFunc p W φ t₁ ≤ bFunc p W φ t₂ := by
  have h1 : ∀ b g, t₁ * W b g ≤ c := fun b g => (mul_le_mul_of_nonneg_right h12 (hW0 b g)).trans (h2 b g)
  have hpg1 := polyGrowth_real_bTerm hW_cont hW0 hW1 ht₁ hc h1
  have hpg2 := polyGrowth_real_bTerm hW_cont hW0 hW1 (ht₁.trans h12) hc h2
  unfold bFunc
  refine mul_le_mul_of_nonneg_left (mixExpect_mono hp
    (fun b => by simpa [sq] using polyGrowth_mul (hpg1 b) (hpg1 b))
    (fun b => by simpa [sq] using polyGrowth_mul (hpg2 b) (hpg2 b)) fun b g => ?_) hφ.le
  have hd1 : 0 < 1 - t₁ * W b g := by linarith [h1 b g]
  have hd2 : 0 < 1 - t₂ * W b g := by linarith [h2 b g]
  have hle : t₁ * W b g / (1 - t₁ * W b g) ≤ t₂ * W b g / (1 - t₂ * W b g) := by
    rw [div_le_div_iff₀ hd1 hd2]; nlinarith [hW0 b g]
  exact pow_le_pow_left₀ (div_nonneg (mul_nonneg ht₁ (hW0 b g)) hd1.le) hle 2

/-- For every `x > zZero(t₁)` and `η > 0`, `Re(bulkTau(x + iη)) > (β φ t₁)⁻¹` (via 1D IVT). -/
private lemma bulkTau_re_gt_of_gt_zZero {C k : ℕ} {p : Fin k → ℝ} (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1)
    {W : Fin k → (Fin (C + k) → ℝ) → ℝ}
    (hW_cont : ∀ b, Continuous (W b)) (hW0 : ∀ b g, 0 ≤ W b g) (hW1 : ∀ b g, W b g ≤ 1)
    {φ β t₁ c x η : ℝ} (hφ : 0 < φ) (hβ : 0 < β) (ht₁ : 0 < t₁) (hc : c < 1)
    (htW : ∀ b g, t₁ * W b g ≤ c) (hx : zZero p W φ β t₁ < x) (hη : 0 < η) :
    (β * φ * t₁)⁻¹ < (bulkTau p W φ β ⟨x, η⟩).re := by
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  set τ₁ : ℝ := (a * t₁)⁻¹
  have hτ₁_pos : 0 < τ₁ := by positivity
  have haτ₁ : a * τ₁ = t₁⁻¹ := by dsimp only [τ₁]; field_simp [ha.ne', ht₁.ne']
  -- Step 1: For every u > zZero(t₁), (bulkTau ⟨u, η⟩).re ≠ τ₁
  have hne_τ₁ : ∀ u : ℝ, zZero p W φ β t₁ < u → (bulkTau p W φ β ⟨u, η⟩).re ≠ τ₁ := by
    intro u hu heq
    set τ := bulkTau p W φ β ⟨u, η⟩
    have hspec := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨u, η⟩) hη
    have hre := congrArg Cx.re hspec.2
    simp only [bulkPhi, Cx.add_re, Cx.sub_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul, sub_zero] at hre
    change τ.re = u - β⁻¹ * mixExpect p W + β⁻¹ * mixExpect p (fun b g =>
      (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)).re) at hre
    rw [heq] at hre
    have hpg_ker := polyGrowth_bulkKernel hW_cont hW0 hW1 ha hspec.1
    have hpg_real : ∀ b, PolyGrowth (C + k) (fun g => -(t₁ * W b g ^ 2 / (1 - t₁ * W b g))) := fun b => by
      have h1 := polyGrowth_neg (polyGrowth_mul (polyGrowth_real_bTerm hW_cont hW0 hW1 ht₁.le hc htW b)
        (polyGrowth_of_bounded (M := 1) (hW_cont b) zero_le_one fun g => by rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g))
      convert h1 using 1; ext g; ring
    have hmono := mixExpect_mono hp hpg_real (fun b => (hpg_ker b).1) fun b g => by
      have hdiv_re : (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)).re =
          W b g ^ 2 * (W b g - a * τ₁) / ((W b g - a * τ₁) ^ 2 + (a * τ.im) ^ 2) := by
        rw [Cx.div_re]; unfold Cx.normSq; simp [heq]
      rw [hdiv_re]
      have hneg : W b g - a * τ₁ < 0 := by
        rw [haτ₁]
        have h1 : t₁ * W b g < 1 := lt_of_le_of_lt (htW b g) hc
        have h2 : W b g < t₁⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht₁, mul_comm]
        linarith
      have hreal_eq : -(t₁ * W b g ^ 2 / (1 - t₁ * W b g)) = W b g ^ 2 * (W b g - a * τ₁) / (W b g - a * τ₁) ^ 2 := by
        rw [haτ₁]
        have hd1 : 1 - t₁ * W b g ≠ 0 := ne_of_gt (by linarith [htW b g])
        have hd2 : W b g - t₁⁻¹ ≠ 0 := ne_of_lt (by rw [← haτ₁]; linarith)
        have hlin : t₁ * (W b g - t₁⁻¹) = -(1 - t₁ * W b g) := by
          rw [mul_sub, mul_inv_cancel₀ ht₁.ne']; ring
        rw [← neg_div, div_eq_div_iff hd1 (pow_ne_zero 2 hd2)]
        linear_combination -W b g ^ 2 * (W b g - t₁⁻¹) * hlin
      rw [hreal_eq]
      have hden1 : 0 < (W b g - a * τ₁) ^ 2 := sq_pos_of_neg hneg
      have hden2 : 0 < (W b g - a * τ₁) ^ 2 + (a * τ.im) ^ 2 := by positivity
      have hnum_le : W b g ^ 2 * (W b g - a * τ₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg.le
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith [sq_nonneg (a * τ.im)]
    have hcomb : mixExpect p W - mixExpect p (fun b g => -(t₁ * W b g ^ 2 / (1 - t₁ * W b g))) =
        mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) := by
      rw [← mixExpect_sub (fun b => polyGrowth_of_bounded (M := 1) (hW_cont b) zero_le_one fun g => by
        rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g) hpg_real]
      refine mixExpect_congr fun b g => ?_
      have hd : 1 - t₁ * W b g ≠ 0 := ne_of_gt (by linarith [htW b g])
      rw [sub_neg_eq_add, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
    have hdist : β⁻¹ * mixExpect p W - β⁻¹ * mixExpect p (fun b g => -(t₁ * W b g ^ 2 / (1 - t₁ * W b g))) =
        β⁻¹ * mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) := by
      rw [← mul_sub, hcomb]
    have hge : u - β⁻¹ * mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) ≤ τ₁ := by
      have h1 := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hβ.le)
      linarith
    have hz0 : zZero p W φ β t₁ = τ₁ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t₁ * W b g)) := rfl
    linarith
  -- Step 2: At large X_big > x, (bulkTau ⟨X_big, η⟩).re > τ₁
  set X_big : ℝ := max (x + 1) (τ₁ + β⁻¹ + (β * a * η)⁻¹ + 1)
  have hX_gt_x : x < X_big := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hX_re : τ₁ < (bulkTau p W φ β ⟨X_big, η⟩).re := by
    set τ := bulkTau p W φ β ⟨X_big, η⟩
    have hspec := bulkTau_spec hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨X_big, η⟩) hη
    have hτ_im : η ≤ τ.im := bulkTau_im_ge hp hp_sum hW_cont hW0 hW1 hφ hβ (z := ⟨X_big, η⟩) hη
    have hre := congrArg Cx.re hspec.2
    simp only [bulkPhi, Cx.add_re, Cx.sub_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul, sub_zero] at hre
    change τ.re = X_big - β⁻¹ * mixExpect p W + β⁻¹ * mixExpect p (fun b g =>
      (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)).re) at hre
    have hW_le1 : mixExpect p W ≤ 1 := by
      have h := mixExpect_mono hp (fun b => polyGrowth_of_bounded (M := 1) (hW_cont b) zero_le_one fun g => by
        rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g) (fun _ => polyGrowth_const (1 : ℝ)) hW1
      rwa [mixExpect_const (C := C) hp_sum 1] at h
    have hker_ge : -(a * η)⁻¹ ≤ mixExpect p (fun b g =>
        (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)).re) := by
      have hpg := polyGrowth_bulkKernel hW_cont hW0 hW1 ha hspec.1
      have hmono := mixExpect_mono hp (fun _ => polyGrowth_const (-(a * η)⁻¹)) (fun b => (hpg b).1) fun b g => by
        have habs : |(Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * τ)).re| ≤ (a * η)⁻¹ := by
          refine (Cx.abs_re_le _).trans ?_
          rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), ← one_div]
          have h1 : W b g ^ 2 ≤ 1 := by nlinarith [hW0 b g, hW1 b g]
          have h2 : a * η ≤ (Cx.ofReal (W b g) - Cx.ofReal a * τ).abs :=
            (mul_le_mul_of_nonneg_left hτ_im ha.le).trans (cx_sub_ofReal_mul_abs_ge ha hspec.1)
          exact div_le_div₀ zero_le_one h1 (by positivity) h2
        linarith [(abs_le.mp habs).1]
      rwa [mixExpect_const (C := C) hp_sum] at hmono
    have hX_big_ge : τ₁ + β⁻¹ + (β * a * η)⁻¹ + 1 ≤ X_big := le_max_right _ _
    have hmul_b : β⁻¹ * (-(a * η)⁻¹) = -(β * a * η)⁻¹ := by field_simp [hβ.ne', ha.ne', hη.ne']
    nlinarith [inv_pos.mpr hβ]
  -- Step 3: Continuity of u ↦ (bulkTau ⟨u, η⟩).re on [x, X_big] via bulkTau_lipschitz + IVT
  have hcont : ContinuousOn (fun u : ℝ => (bulkTau p W φ β ⟨u, η⟩).re) (Set.Icc x X_big) := by
    set L := (1 - (β ^ 2 * φ * η ^ 2 + 1)⁻¹)⁻¹
    have hq_lt1 : (β ^ 2 * φ * η ^ 2 + 1)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; nlinarith [sq_pos_of_pos hη, mul_pos (sq_pos_of_pos hβ) hφ]
    have hL : 0 < L := inv_pos.mpr (sub_pos.mpr hq_lt1)
    intro u₀ _
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun u _ hu => ?_⟩
    rw [Real.dist_eq] at hu ⊢
    have hlip := bulkTau_lipschitz hp hp_sum hW_cont hW0 hW1 hφ hβ hη (z₁ := ⟨u, η⟩) (z₂ := ⟨u₀, η⟩) le_rfl le_rfl
    have hdu : (Cx.mk u η - Cx.mk u₀ η).abs = |u - u₀| := by
      have : Cx.mk u η - Cx.mk u₀ η = Cx.ofReal (u - u₀) := by ext <;> simp
      rw [this, Cx.abs_ofReal]
    rw [hdu] at hlip
    have hre_le : |(bulkTau p W φ β ⟨u, η⟩).re - (bulkTau p W φ β ⟨u₀, η⟩).re| ≤ L * |u - u₀| := by
      rw [← Cx.sub_re]; exact (Cx.abs_re_le _).trans hlip
    have hlt : |u - u₀| * (L + 1) < ε := (lt_div_iff₀ (by positivity)).mp hu
    nlinarith [abs_nonneg (u - u₀)]
  by_contra hle
  push_neg at hle
  have hmem : τ₁ ∈ Set.Icc ((bulkTau p W φ β ⟨x, η⟩).re) ((bulkTau p W φ β ⟨X_big, η⟩).re) := ⟨hle, hX_re.le⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hX_gt_x.le hcont hmem
  exact hne_τ₁ u (hx.trans_le hu_mem.1) hu_eq

/-- Spectral-edge upper bound: if `bFunc(t₁) < 1` with `t₁ * W ≤ c < 1`, then `sSup ν.support ≤ zZero(t₁)`. -/
lemma effectiveBulkLaw_sSup_le_zZero {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β t₁ c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (ht₁ : 0 < t₁) (hc₀ : c₀ < 1) (htW : ∀ b g, t₁ * fWeight M c α G β b g ≤ c₀)
    (hB : bFunc p (fWeight M c α G β) φ t₁ < 1) :
    sSup (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support ≤
      zZero p (fWeight M c α G β) φ β t₁ := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  let ν := effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  set τ₁ : ℝ := (a * t₁)⁻¹
  have hτ₁ : 0 < τ₁ := by positivity
  have haτ₁ : a * τ₁ = t₁⁻¹ := by dsimp only [τ₁]; field_simp [ha.ne', ht₁.ne']
  set C_bd : ℝ := (1 - bFunc p W φ t₁)⁻¹ * (τ₁ ^ 2)⁻¹
  have hC_bd : 0 ≤ C_bd := by positivity [sub_pos.mpr hB]
  -- For every x > zZero(t₁) and η ∈ (0, 1), Im S(x + iη) ≤ C_bd * η
  have him_le : ∀ x : ℝ, zZero p W φ β t₁ < x → ∀ η : ℝ, 0 < η →
      (ν.stieltjes ⟨x, η⟩).im ≤ C_bd * η := by
    intro x hx η hη
    rw [effectiveBulkLaw_stieltjes_eq M p c α φ β G hp hp_sum hφ hβ hη]
    set τ := bulkTau p W φ β ⟨x, η⟩
    have hspec := bulkTau_spec hp hp_sum hWc hW0 hW1 hφ hβ (z := ⟨x, η⟩) hη
    have hre_gt : τ₁ < τ.re := bulkTau_re_gt_of_gt_zZero hp hp_sum hWc hW0 hW1 hφ hβ ht₁ hc₀ htW hx hη
    have hpg_ker := polyGrowth_bulkKernel hWc hW0 hW1 ha hspec.1
    have hpg_b := polyGrowth_real_bTerm hWc hW0 hW1 ht₁.le hc₀ htW
    have hE2_le : φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) ≤
        bFunc p W φ t₁ := by
      refine mul_le_mul_of_nonneg_left (mixExpect_mono hp
        (fun b => by
          have hcont : Continuous (fun g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) := by
            have hd : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) := by
              have heq : (fun g => (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq) =
                  fun g => (W b g - a * τ.re) ^ 2 + (a * τ.im) ^ 2 := by ext g; unfold Cx.normSq; simp
              rw [heq]; exact (((hWc b).sub continuous_const).pow 2).add continuous_const
            exact ((hWc b).pow 2).div hd fun g => (Cx.normSq_pos (cx_sub_ofReal_mul_ne_zero ha hspec.1)).ne'
          exact polyGrowth_of_bounded (M := (a * τ.im)⁻¹ ^ 2) hcont (by positivity) fun g => by
            rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Cx.normSq_nonneg _)), inv_pow, ← one_div]
            exact div_le_div₀ zero_le_one (by nlinarith [hW0 b g, hW1 b g]) (by positivity [hspec.1])
              cx_sub_ofReal_mul_normSq_ge)
        (fun b => by simpa [sq] using polyGrowth_mul (hpg_b b) (hpg_b b)) fun b g => ?_) hφ.le
      have hden_gt : 0 < a * τ₁ - W b g := by
        rw [haτ₁]
        have h1 : t₁ * W b g < 1 := lt_of_le_of_lt (htW b g) hc₀
        have h2 : W b g < t₁⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht₁, mul_comm]
        linarith
      have hns_ge : (a * τ₁ - W b g) ^ 2 ≤ (Cx.ofReal (W b g) - Cx.ofReal a * τ).normSq := by
        unfold Cx.normSq; simp only [Cx.sub_re, Cx.sub_im, Cx.mul_re, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im,
          zero_mul, sub_zero]
        have h1 : a * τ₁ - W b g ≤ a * τ.re - W b g := by nlinarith
        nlinarith [sq_nonneg (a * τ.im)]
      have heq_r : (t₁ * W b g / (1 - t₁ * W b g)) ^ 2 = W b g ^ 2 / (a * τ₁ - W b g) ^ 2 := by
        rw [haτ₁]
        have hd1 : 1 - t₁ * W b g ≠ 0 := ne_of_gt (by linarith [htW b g])
        have hd2 : t₁⁻¹ - W b g ≠ 0 := ne_of_gt (by rwa [← haτ₁])
        have hlin : t₁ * (t₁⁻¹ - W b g) = 1 - t₁ * W b g := by rw [mul_sub, mul_inv_cancel₀ ht₁.ne']
        rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2)]
        have : (t₁ * W b g) ^ 2 * (t₁⁻¹ - W b g) ^ 2 = W b g ^ 2 * (t₁ * (t₁⁻¹ - W b g)) ^ 2 := by ring
        rw [this, hlin]
      rw [heq_r]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hden_gt) hns_ge
    have him_eq := bulkPhi_im_eq p hWc hW0 hW1 hφ hβ ⟨x, η⟩ τ hspec.1
    rw [← hspec.2] at him_eq
    have hτ_im_le : τ.im ≤ (1 - bFunc p W φ t₁)⁻¹ * η := by
      have h1 : (1 - bFunc p W φ t₁) * τ.im ≤ η := by
        have hmul := mul_le_mul_of_nonneg_left hE2_le hspec.1.le
        linarith
      rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hB), mul_comm]; exact h1
    have hτ_ns : τ₁ ^ 2 ≤ τ.normSq := by unfold Cx.normSq; nlinarith [sq_nonneg τ.im]
    have hS_im : (bulkS p W φ β ⟨x, η⟩).im = τ.im / τ.normSq := by
      change (-(τ⁻¹)).im = _; simp only [Cx.neg_im, Cx.inv_im, neg_div, neg_neg]
    rw [hS_im]
    calc τ.im / τ.normSq ≤ ((1 - bFunc p W φ t₁)⁻¹ * η) / τ₁ ^ 2 :=
          div_le_div₀ (by positivity [sub_pos.mpr hB]) hτ_im_le (sq_pos_of_pos hτ₁) hτ_ns
      _ = C_bd * η := by dsimp only [C_bd]; ring
  -- Every z > zZero(t₁) is outside ν.support
  have hnot : ∀ z : ℝ, zZero p W φ β t₁ < z → z ∉ ν.support := fun z hz =>
    ν.support_disjoint_of_im_stieltjes_le (a := (zZero p W φ β t₁ + z) / 2) (b := z + 1)
      (by linarith) hC_bd (fun x hx η hη => him_le x (by linarith [hx.1]) η hη.1) z ⟨by linarith, by linarith⟩
  refine csSup_le ν.support_nonempty fun z hz => ?_
  by_contra hgt; push_neg at hgt; exact hnot z hgt hz

/-- Exact branch identification: if `bFunc(t₁) < 1` and `0 < t < t₁`, then `zZero(t) > sSup ν.support`
and `ν.stieltjesReal (zZero t) = -(β * φ * t)`. -/
lemma effectiveBulkLaw_branch_id {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β t t₁ c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (ht : 0 < t) (htt₁ : t < t₁) (hc₀ : c₀ < 1) (htW : ∀ b g, t₁ * fWeight M c α G β b g ≤ c₀)
    (hB : bFunc p (fWeight M c α G β) φ t₁ < 1) :
    sSup (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support < zZero p (fWeight M c α G β) φ β t ∧
    (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal (zZero p (fWeight M c α G β) φ β t) =
      -(β * φ * t) := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  let ν := effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ
  have ht₁ : 0 < t₁ := ht.trans htt₁
  have htW_t : ∀ b g, t * W b g ≤ c₀ := fun b g => (mul_le_mul_of_nonneg_right htt₁.le (hW0 b g)).trans (htW b g)
  have hBt_le : bFunc p W φ t ≤ bFunc p W φ t₁ := bFunc_mono hp hWc hW0 hW1 hφ ht.le htt₁.le hc₀ htW
  have hBt : bFunc p W φ t < 1 := hBt_le.trans_lt hB
  -- Step 1: zZero(t₁) < zZero(t) via zZero_diff_formula + Cauchy-Schwarz
  have hz_gt : zZero p W φ β t₁ < zZero p W φ β t := by
    have hdiff := zZero_diff_formula (p := p) hWc hW0 hW1 hφ hβ ht ht₁ hc₀ htW_t htW
    have hcs := mixExpect_cs hp (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t)
      (polyGrowth_real_bTerm hWc hW0 hW1 ht₁.le hc₀ htW)
    have hprod_lt1 : φ * mixExpect p (fun b g => (t * W b g / (1 - t * W b g)) * (t₁ * W b g / (1 - t₁ * W b g))) < 1 := by
      have h1 : (φ * mixExpect p (fun b g => (t * W b g / (1 - t * W b g)) * (t₁ * W b g / (1 - t₁ * W b g)))) ^ 2 ≤
          bFunc p W φ t * bFunc p W φ t₁ := by
        unfold bFunc; rw [mul_pow]; nlinarith [sq_nonneg φ]
      have hBt_nn : 0 ≤ bFunc p W φ t := mul_nonneg hφ.le (mixExpect_nonneg hp
        (fun b => by simpa [sq] using (polyGrowth_mul (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b)
          (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b))) fun _ _ => sq_nonneg _)
      have hsq_lt : (φ * mixExpect p (fun b g => (t * W b g / (1 - t * W b g)) * (t₁ * W b g / (1 - t₁ * W b g)))) ^ 2 < 1 := by
        nlinarith [hBt, hB, hBt_nn]
      nlinarith [sq_nonneg (φ * mixExpect p (fun b g => (t * W b g / (1 - t * W b g)) * (t₁ * W b g / (1 - t₁ * W b g))) - 1)]
    have hpos_f : 0 < (t₁ - t) / (β * φ * t * t₁) := div_pos (sub_pos.mpr htt₁) (by positivity)
    nlinarith
  have hsSup_lt : sSup ν.support < zZero p W φ β t :=
    (effectiveBulkLaw_sSup_le_zZero M p c α φ β t₁ c₀ G hp hp_sum hφ hβ ht₁ hc₀ htW hB).trans_lt hz_gt
  refine ⟨hsSup_lt, ?_⟩
  -- Step 2: τ(zZero(t) + iη) → (β φ t)⁻¹ as η → 0⁺ via (τ - τ_t)(1 - D(τ, τ_t)) = iη
  set x : ℝ := zZero p W φ β t
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  set τ₀ : ℝ := (a * t)⁻¹
  have hτ₀ : 0 < τ₀ := by positivity
  have haτ₀ : a * τ₀ = t⁻¹ := by dsimp only [τ₀]; field_simp [ha.ne', ht.ne']
  have hBt_nn : 0 ≤ bFunc p W φ t := mul_nonneg hφ.le (mixExpect_nonneg hp
    (fun b => by simpa [sq] using (polyGrowth_mul (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b)
      (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b))) fun _ _ => sq_nonneg _)
  have hsqB_lt1 : Real.sqrt (bFunc p W φ t) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; simpa using hBt
  have hτ_dist : ∀ η : ℝ, 0 < η →
      (bulkTau p W φ β ⟨x, η⟩ - Cx.ofReal τ₀).abs ≤ η / (1 - Real.sqrt (bFunc p W φ t)) := by
    intro η hη
    set τ := bulkTau p W φ β ⟨x, η⟩
    have hspec := bulkTau_spec hp hp_sum hWc hW0 hW1 hφ hβ (z := ⟨x, η⟩) hη
    -- Real fixed point identity: Cx.ofReal τ₀ = bulkPhi (Cx.ofReal x) (Cx.ofReal τ₀)
    have hker_pt : ∀ b g, (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * Cx.ofReal τ₀)).re =
        -(t * W b g ^ 2 / (1 - t * W b g)) := fun b g => by
      rw [← Cx.ofReal_mul, ← Cx.ofReal_sub, ← Cx.ofReal_div, Cx.ofReal_re, haτ₀]
      have hd1 : 1 - t * W b g ≠ 0 := ne_of_gt (by linarith [htW_t b g])
      have hd2 : W b g - t⁻¹ ≠ 0 := ne_of_lt (by
        have h1 : t * W b g < 1 := lt_of_le_of_lt (htW_t b g) hc₀
        have h2 : W b g < t⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht, mul_comm]
        linarith)
      have hlin : t * (W b g - t⁻¹) = -(1 - t * W b g) := by rw [mul_sub, mul_inv_cancel₀ ht.ne']; ring
      rw [← neg_div, div_eq_div_iff hd2 hd1]
      linear_combination W b g ^ 2 * hlin
    have hreal_fix : Cx.ofReal τ₀ = bulkPhi p W φ β (Cx.ofReal x) (Cx.ofReal τ₀) := by
      ext
      · simp only [bulkPhi, Cx.add_re, Cx.sub_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul, sub_zero]
        change τ₀ = x - β⁻¹ * mixExpect p W + β⁻¹ * mixExpect p (fun b g =>
          (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * Cx.ofReal τ₀)).re)
        rw [mixExpect_congr hker_pt]
        have hcomb : mixExpect p W - mixExpect p (fun b g => -(t * W b g ^ 2 / (1 - t * W b g))) =
            mixExpect p (fun b g => W b g / (1 - t * W b g)) := by
          have hpg_r : ∀ b, PolyGrowth (C + k) (fun g => -(t * W b g ^ 2 / (1 - t * W b g))) := fun b => by
            have h1 := polyGrowth_neg (polyGrowth_mul (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b)
              (polyGrowth_of_bounded (M := 1) (hWc b) zero_le_one fun g => by rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g))
            convert h1 using 1; ext g; ring
          rw [← mixExpect_sub (fun b => polyGrowth_of_bounded (M := 1) (hWc b) zero_le_one fun g => by
            rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g) hpg_r]
          refine mixExpect_congr fun b g => ?_
          have hd : 1 - t * W b g ≠ 0 := ne_of_gt (by linarith [htW_t b g])
          rw [sub_neg_eq_add, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
        have hdist : β⁻¹ * mixExpect p W - β⁻¹ * mixExpect p (fun b g => -(t * W b g ^ 2 / (1 - t * W b g))) =
            β⁻¹ * mixExpect p (fun b g => W b g / (1 - t * W b g)) := by rw [← mul_sub, hcomb]
        have hx_def : x = τ₀ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t * W b g)) := rfl
        linarith
      · simp only [bulkPhi, Cx.add_im, Cx.sub_im, Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im,
          zero_mul, add_zero, sub_zero, zero_add]
        change 0 = β⁻¹ * mixExpect p (fun b g =>
          (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * Cx.ofReal τ₀)).im)
        have hz : mixExpect p (fun b g => (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal a * Cx.ofReal τ₀)).im) = 0 := by
          rw [mixExpect_congr fun b g => by rw [← Cx.ofReal_mul, ← Cx.ofReal_sub, ← Cx.ofReal_div, Cx.ofReal_im]]
          exact mixExpect_const (C := C) hp_sum 0
        rw [hz, mul_zero]
    -- Define D_r and its integrand F, establishing PolyGrowth first
    set D_r : Cx := bulkD p W φ β τ (Cx.ofReal τ₀)
    let A : Fin k → (Fin (C + k) → ℝ) → ℝ := fun b g => W b g / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).abs
    let B : Fin k → (Fin (C + k) → ℝ) → ℝ := fun b g => t * W b g / (1 - t * W b g)
    let F : Fin k → (Fin (C + k) → ℝ) → Cx := fun b g =>
      Cx.ofReal (W b g ^ 2) / ((Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ) * (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀))
    have hF_abs : ∀ b g, (F b g).abs = A b g * B b g := fun b g => by
      dsimp only [F, A, B]
      rw [Cx.abs_div, Cx.abs_ofReal, abs_of_nonneg (sq_nonneg _), Cx.abs_mul,
        ← Cx.ofReal_mul, ← Cx.ofReal_sub, Cx.abs_ofReal]
      have hβφτ₀ : β * φ * τ₀ = t⁻¹ := haτ₀
      rw [hβφτ₀]
      have h1 : t * W b g < 1 := lt_of_le_of_lt (htW_t b g) hc₀
      have h2 : W b g < t⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht, mul_comm]
      rw [abs_of_neg (by linarith)]
      have hd1 : 1 - t * W b g ≠ 0 := ne_of_gt (by linarith)
      have hd2 : -(W b g - t⁻¹) ≠ 0 := ne_of_gt (by linarith)
      have hd3 : (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).abs ≠ 0 :=
        (Cx.abs_pos (cx_sub_ofReal_mul_ne_zero ha hspec.1)).ne'
      have hlin : t * (-(W b g - t⁻¹)) = 1 - t * W b g := by rw [mul_neg, mul_sub, mul_inv_cancel₀ ht.ne']; ring
      rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hd3 hd2) (mul_ne_zero hd3 hd1)]
      linear_combination -W b g ^ 2 * (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).abs * hlin
    have hF_pg : ∀ b, PolyGrowth (C + k) (fun g => (F b g).re) ∧ PolyGrowth (C + k) (fun g => (F b g).im) ∧
        PolyGrowth (C + k) (fun g => (F b g).abs) ∧ PolyGrowth (C + k) (A b) := fun b => by
      have hden_c : Continuous (fun g => (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) := by
        have heq : (fun g => (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) =
            fun g => (W b g - (β * φ) * τ.re) ^ 2 + ((β * φ) * τ.im) ^ 2 := by ext g; unfold Cx.normSq; simp
        rw [heq]; exact (((hWc b).sub continuous_const).pow 2).add continuous_const
      have hA_c : Continuous (A b) := (hWc b).div (Real.continuous_sqrt.comp hden_c) fun g =>
        (Cx.abs_pos (cx_sub_ofReal_mul_ne_zero ha hspec.1)).ne'
      have hA_pg : PolyGrowth (C + k) (A b) := polyGrowth_of_bounded (M := (a * τ.im)⁻¹) hA_c (by positivity [hspec.1]) fun g => by
        rw [abs_of_nonneg (div_nonneg (hW0 b g) (Cx.abs_nonneg _)), ← one_div]
        exact div_le_div₀ zero_le_one (hW1 b g) (by positivity [hspec.1]) (cx_sub_ofReal_mul_abs_ge ha hspec.1)
      have hB_pg := polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b
      have hF_eq : ∀ g, F b g = (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)) *
          Cx.ofReal (-(t / (1 - t * W b g))) := fun g => by
        dsimp only [F]; rw [← Cx.ofReal_mul, ← Cx.ofReal_sub, show β * φ * τ₀ = t⁻¹ from haτ₀, ← div_div]
        have h1 : t * W b g < 1 := lt_of_le_of_lt (htW_t b g) hc₀
        have hd1 : 1 - t * W b g ≠ 0 := ne_of_gt (by linarith)
        have h2 : W b g < t⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht, mul_comm]
        have hd2 : W b g - t⁻¹ ≠ 0 := ne_of_lt (by linarith)
        have hinv_eq : (Cx.ofReal (W b g - t⁻¹))⁻¹ = Cx.ofReal (-(t / (1 - t * W b g))) := by
          rw [← one_div, ← Cx.ofReal_one, ← Cx.ofReal_div]
          congr 1
          have hlin : t * (W b g - t⁻¹) = -(1 - t * W b g) := by rw [mul_sub, mul_inv_cancel₀ ht.ne']; ring
          rw [← neg_div, div_eq_div_iff hd2 hd1]
          linear_combination hlin
        rw [div_eq_mul_inv, hinv_eq]
      have hker := polyGrowth_bulkKernel hWc hW0 hW1 ha hspec.1 b
      have hfac_pg : PolyGrowth (C + k) (fun g => -(t / (1 - t * W b g))) := by
        have hc : Continuous (fun g => -(t / (1 - t * W b g))) :=
          (continuous_const.div (continuous_const.sub (continuous_const.mul (hWc b))) fun g =>
            ne_of_gt (by linarith [htW_t b g])).neg
        exact polyGrowth_of_bounded (M := t / (1 - c₀)) hc (by positivity [sub_pos.mpr hc₀]) fun g => by
          rw [abs_neg, abs_of_nonneg (div_nonneg ht.le (by linarith [htW_t b g]))]
          exact div_le_div_of_nonneg_left ht.le (sub_pos.mpr hc₀) (by linarith [htW_t b g])
      have hre_pg : PolyGrowth (C + k) (fun g => (F b g).re) := by
        have heq : (fun g => (F b g).re) = fun g =>
            (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).re * (-(t / (1 - t * W b g))) :=
          funext fun g => by rw [hF_eq g]; simp only [Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, mul_zero, sub_zero]
        rw [heq]; exact polyGrowth_mul hker.1 hfac_pg
      have him_pg : PolyGrowth (C + k) (fun g => (F b g).im) := by
        have heq : (fun g => (F b g).im) = fun g =>
            (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)).im * (-(t / (1 - t * W b g))) :=
          funext fun g => by rw [hF_eq g]; simp only [Cx.mul_im, Cx.ofReal_re, Cx.ofReal_im, mul_zero, zero_add]
        rw [heq]; exact polyGrowth_mul hker.2.1 hfac_pg
      have habs_pg : PolyGrowth (C + k) (fun g => (F b g).abs) := by
        have heq : (fun g => (F b g).abs) = fun g => A b g * B b g := funext (hF_abs b)
        rw [heq]; exact polyGrowth_mul hA_pg hB_pg
      exact ⟨hre_pg, him_pg, habs_pg, hA_pg⟩
    -- Algebraic difference: (τ - τ₀) * (1 - D_real) = Cx.mk 0 η
    have hdiff_id : (τ - Cx.ofReal τ₀) * (1 - D_r) = Cx.mk 0 η := by
      have hpg1 := polyGrowth_bulkKernel hWc hW0 hW1 ha hspec.1
      have hpg2_re : ∀ b, PolyGrowth (C + k) (fun g => (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀)).re) := fun b => by
        have hrew : (fun g => (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀)).re) =
            fun g => -(t * W b g ^ 2 / (1 - t * W b g)) := funext (hker_pt b)
        rw [hrew]
        have h1 := polyGrowth_neg (polyGrowth_mul (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b)
          (polyGrowth_of_bounded (M := 1) (hWc b) zero_le_one fun g => by rw [abs_of_nonneg (hW0 b g)]; exact hW1 b g))
        convert h1 using 1; ext g; ring
      have hpg2_im : ∀ b, PolyGrowth (C + k) (fun g => (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀)).im) := fun b => by
        have hrew : (fun g => (Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀)).im) = fun _ => 0 :=
          funext fun g => by rw [← Cx.ofReal_mul, ← Cx.ofReal_sub, ← Cx.ofReal_div, Cx.ofReal_im]
        rw [hrew]; exact polyGrowth_const 0
      have hsub_phi : τ - Cx.ofReal τ₀ = Cx.mk 0 η + (τ - Cx.ofReal τ₀) * D_r := by
        have h1 : τ - Cx.ofReal τ₀ = bulkPhi p W φ β ⟨x, η⟩ τ - bulkPhi p W φ β (Cx.ofReal x) (Cx.ofReal τ₀) := by
          rw [← hspec.2, ← hreal_fix]
        conv_lhs => rw [h1]
        unfold bulkPhi D_r bulkD
        have hzx : Cx.mk x η - Cx.ofReal x = Cx.mk 0 η := by ext <;> simp
        have hcmix : Cx.ofReal β⁻¹ * cmixExpect p (fun b g => Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ)) -
            Cx.ofReal β⁻¹ * cmixExpect p (fun b g => Cx.ofReal (W b g ^ 2) / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀)) =
            (τ - Cx.ofReal τ₀) * (Cx.ofReal φ * cmixExpect p F) := by
          rw [← mul_sub, ← cmixExpect_sub (fun b => (hpg1 b).1) (fun b => (hpg1 b).2.1) hpg2_re hpg2_im,
            ← mul_assoc,
            ← cmixExpect_const_mul (Cx.ofReal β⁻¹)
              (fun b => polyGrowth_sub (hpg1 b).1 (hpg2_re b)) (fun b => polyGrowth_sub (hpg1 b).2.1 (hpg2_im b)),
            ← cmixExpect_const_mul ((τ - Cx.ofReal τ₀) * Cx.ofReal φ) (fun b => (hF_pg b).1) (fun b => (hF_pg b).2.1)]
          refine cmixExpect_congr fun b g => ?_
          dsimp only [F]
          have hne1 := cx_sub_ofReal_mul_ne_zero (w := W b g) ha hspec.1
          have hne2 : Cx.ofReal (W b g) - Cx.ofReal (β * φ) * Cx.ofReal τ₀ ≠ 0 := fun h0 => by
            have := congrArg Cx.re h0; simp only [Cx.sub_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, mul_zero,
              sub_zero, Cx.zero_re] at this
            have hβφτ₀ : β * φ * τ₀ = t⁻¹ := haτ₀
            rw [hβφτ₀] at this
            have h1 : t * W b g < 1 := lt_of_le_of_lt (htW_t b g) hc₀
            have h2 : W b g < t⁻¹ := by rwa [inv_eq_one_div, lt_div_iff₀ ht, mul_comm]
            linarith
          have hinv_b : Cx.ofReal β⁻¹ * Cx.ofReal β = 1 := by
            rw [← Cx.ofReal_mul, inv_mul_cancel₀ hβ.ne', Cx.ofReal_one]
          rw [div_sub_div _ _ hne1 hne2, ← mul_div_assoc, ← mul_div_assoc,
            div_eq_div_iff (mul_ne_zero hne1 hne2) (mul_ne_zero hne1 hne2), Cx.ofReal_mul β φ]
          linear_combination (τ - Cx.ofReal τ₀) * Cx.ofReal φ * Cx.ofReal (W b g ^ 2) *
            ((Cx.ofReal (W b g) - Cx.ofReal β * Cx.ofReal φ * τ) *
              (Cx.ofReal (W b g) - Cx.ofReal β * Cx.ofReal φ * Cx.ofReal τ₀)) * hinv_b
        change _ = Cx.mk 0 η + (τ - Cx.ofReal τ₀) * (Cx.ofReal φ * cmixExpect p F)
        linear_combination hzx + hcmix
      linear_combination hsub_phi
    -- Bound |D_r| ≤ √(bFunc(t)) via Cauchy-Schwarz
    have hD_le : D_r.abs ≤ Real.sqrt (bFunc p W φ t) := by
      have him := bulkPhi_im_eq p hWc hW0 hW1 hφ hβ ⟨x, η⟩ τ hspec.1
      rw [← hspec.2] at him
      have hE1_le1 : φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) ≤ 1 := by
        have h1 : τ.im * (φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq)) ≤ τ.im * 1 := by
          linarith
        exact le_of_mul_le_mul_left h1 hspec.1
      dsimp only [D_r, bulkD]
      rw [Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hφ]
      have hcm := abs_cmixExpect_le hp (fun b => (hF_pg b).1) (fun b => (hF_pg b).2.1) (fun b => (hF_pg b).2.2.1)
      rw [mixExpect_congr hF_abs] at hcm
      have hcs := mixExpect_cs hp (fun b => (hF_pg b).2.2.2) (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t)
      have hA2_eq : mixExpect p (fun b g => A b g ^ 2) =
          mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq) :=
        mixExpect_congr fun b g => by dsimp only [A]; rw [div_pow, Cx.abs_sq]
      rw [hA2_eq] at hcs
      refine (mul_le_mul_of_nonneg_left hcm hφ.le).trans (Real.le_sqrt_of_sq_le ?_)
      rw [mul_pow]; unfold bFunc
      have hB_nn : 0 ≤ mixExpect p (fun b g => B b g ^ 2) := mixExpect_nonneg hp
        (fun b => by simpa [sq] using (polyGrowth_mul (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b)
          (polyGrowth_real_bTerm hWc hW0 hW1 ht.le hc₀ htW_t b))) fun _ _ => sq_nonneg _
      have hφB : 0 ≤ φ * mixExpect p (fun b g => B b g ^ 2) := mul_nonneg hφ.le hB_nn
      have h1 : φ ^ 2 * mixExpect p (fun b g => A b g * B b g) ^ 2 ≤
          (φ * mixExpect p (fun b g => W b g ^ 2 / (Cx.ofReal (W b g) - Cx.ofReal (β * φ) * τ).normSq)) *
          (φ * mixExpect p (fun b g => B b g ^ 2)) := by nlinarith [sq_nonneg φ, hcs]
      exact h1.trans (by nlinarith [hE1_le1, hφB])
    have hlow : 1 - Real.sqrt (bFunc p W φ t) ≤ (1 - D_r).abs := by
      have h1 := Cx.abs_sub_abs_le 1 D_r
      rw [show (1 : Cx).abs = 1 by simp [Cx.abs, Cx.normSq]] at h1; linarith
    have hid := congrArg Cx.abs hdiff_id
    rw [Cx.abs_mul] at hid
    have hη_abs : (Cx.mk 0 η).abs = η := by
      rw [Cx.abs, Cx.normSq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.sqrt_sq hη.le]
    rw [hη_abs] at hid
    rw [le_div_iff₀ (sub_pos.mpr hsqB_lt1), mul_comm]
    calc (1 - Real.sqrt (bFunc p W φ t)) * (τ - Cx.ofReal τ₀).abs
        ≤ (1 - D_r).abs * (τ - Cx.ofReal τ₀).abs := mul_le_mul_of_nonneg_right hlow (Cx.abs_nonneg _)
      _ = η := by rw [mul_comm]; exact hid
  -- Step 3: Pass η → 0⁺ in (ν.stieltjes ⟨x, η⟩).re = (bulkS ⟨x, η⟩).re
  have hS_lim : Tendsto (fun η : ℝ => (bulkS p W φ β ⟨x, η⟩).re) (𝓝[>] 0) (𝓝 (-(a * t))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set d₁ : ℝ := (1 - Real.sqrt (bFunc p W φ t)) * min (τ₀ / 2) (ε * τ₀ ^ 2 / 4)
    have hd₁ : 0 < d₁ := mul_pos (sub_pos.mpr hsqB_lt1) (lt_min (by positivity) (by positivity))
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hd₁] with η hη hη_lt
    have hη_pos : 0 < η := hη
    have hdist := hτ_dist η hη_pos
    have hdist_lt : (bulkTau p W φ β ⟨x, η⟩ - Cx.ofReal τ₀).abs < min (τ₀ / 2) (ε * τ₀ ^ 2 / 4) := by
      have hlt : η / (1 - Real.sqrt (bFunc p W φ t)) < min (τ₀ / 2) (ε * τ₀ ^ 2 / 4) := by
        rw [div_lt_iff₀ (sub_pos.mpr hsqB_lt1)]; linarith [hη_lt.2]
      exact hdist.trans_lt hlt
    set τ := bulkTau p W φ β ⟨x, η⟩
    have hτ_ge : τ₀ / 2 ≤ τ.abs := by
      have h1 := Cx.abs_sub_abs_le (Cx.ofReal τ₀) τ
      rw [Cx.abs_ofReal, abs_of_pos hτ₀, Cx.abs_sub_rev] at h1
      linarith [hdist_lt.trans_le (min_le_left _ _)]
    have hτ_ne : τ ≠ 0 := Cx.abs_eq_zero.not.mp (ne_of_gt (by linarith))
    have hτ₀_ne : Cx.ofReal τ₀ ≠ 0 := fun h0 => hτ₀.ne' (congrArg Cx.re h0)
    have hS_diff : bulkS p W φ β ⟨x, η⟩ - Cx.ofReal (-(a * t)) = (τ - Cx.ofReal τ₀) / (τ * Cx.ofReal τ₀) := by
      have h1 : Cx.ofReal (-(a * t)) = -(Cx.ofReal τ₀)⁻¹ := by
        dsimp only [τ₀]; ext
        · simp [Cx.inv_re, Cx.normSq]; field_simp [ha.ne', ht.ne']
        · simp [Cx.inv_im, Cx.normSq]
      change -τ⁻¹ - _ = _; rw [h1]; field_simp [hτ_ne, hτ₀_ne]; ring
    rw [Real.dist_eq, ← Cx.ofReal_re (-(a * t)), ← Cx.sub_re, hS_diff]
    refine (Cx.abs_re_le _).trans_lt ?_
    rw [Cx.abs_div, Cx.abs_mul, Cx.abs_ofReal, abs_of_pos hτ₀]
    have hden : τ₀ ^ 2 / 2 ≤ τ.abs * τ₀ := by nlinarith
    calc (τ - Cx.ofReal τ₀).abs / (τ.abs * τ₀)
        ≤ (τ - Cx.ofReal τ₀).abs / (τ₀ ^ 2 / 2) := div_le_div_of_nonneg_left (Cx.abs_nonneg _) (by positivity) hden
      _ < (ε * τ₀ ^ 2 / 4) / (τ₀ ^ 2 / 2) := div_lt_div_of_pos_right (hdist_lt.trans_le (min_le_right _ _)) (by positivity)
      _ = ε / 2 := by field_simp [hτ₀.ne']; ring
      _ < ε := by linarith
  have hbdd := (effectiveBulkLaw_support_bounded M p c α φ β G hp hp_sum hφ hβ).1
  have hν_lim := (ν.tendsto_stieltjes_real hbdd hsSup_lt).1
  have hcongr : Tendsto (fun η : ℝ => (ν.stieltjes ⟨x, η⟩).re) (𝓝[>] 0) (𝓝 (-(a * t))) :=
    hS_lim.congr' (eventually_nhdsWithin_of_forall fun η hη =>
      (congrArg Cx.re (effectiveBulkLaw_stieltjes_eq M p c α φ β G hp hp_sum hφ hβ (Set.mem_Ioi.mp hη))).symm)
  exact tendsto_nhds_unique hν_lim hcongr

/-- Continuity and decay at `+∞` of `F.stieltjesReal` on `(sSup F.support, ∞)` for compactly supported `F`. -/
lemma ProbLaw.stieltjesReal_continuousOn_and_tendsto (F : ProbLaw)
    (hbdd_above : BddAbove F.support) (hbdd_below : BddBelow F.support) :
    ContinuousOn F.stieltjesReal (Set.Ioi (sSup F.support)) ∧
    Tendsto F.stieltjesReal atTop (𝓝 0) := by
  set A : ℝ := sInf F.support - 1
  have hA : A < sInf F.support := by dsimp only [A]; linarith
  constructor
  · intro x₀ hx₀
    have hx₀_gt : sSup F.support < x₀ := hx₀
    set B : ℝ := (sSup F.support + x₀) / 2
    have hB1 : sSup F.support < B := by dsimp only [B]; linarith
    have hB2 : B < x₀ := by dsimp only [B]; linarith
    have hAB : A ≤ B := by
      obtain ⟨s₀, hs₀⟩ := F.support_nonempty
      exact (hA.trans_le (csInf_le hbdd_below hs₀)).le.trans ((le_csSup hbdd_above hs₀).trans_lt hB1).le
    set d : ℝ := (x₀ - B) / 2
    have hd : 0 < d := by positivity [sub_pos.mpr hB2]
    set L_K : ℝ := (x₀ + 1 - A) * 2 / d ^ 4 + 1 / d ^ 2
    have hLK : 0 < L_K := by positivity [show 0 < x₀ + 1 - A by linarith]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min d (min 1 (ε / ((L_K * (B - A + 1)) + 1))),
      lt_min hd (lt_min zero_lt_one (by positivity [sub_nonneg.mpr hAB])), fun x _ hx_dist => ?_⟩
    rw [Real.dist_eq] at hx_dist ⊢
    have hxd : |x - x₀| < d := hx_dist.trans_le (min_le_left _ _)
    have hx1 : |x - x₀| < 1 := hx_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hBx : B + d ≤ x := by dsimp only [d] at hxd ⊢; linarith [(abs_lt.mp hxd).1]
    have hBx_lt : B < x := by linarith
    rw [F.stieltjesReal_compact_formula hbdd_above hbdd_below hA hB1 hBx_lt,
      F.stieltjesReal_compact_formula hbdd_above hbdd_below hA hB1 hB2]
    have hinv_diff : |(A - x)⁻¹ - (A - x₀)⁻¹| ≤ (1 / d ^ 2) * |x - x₀| := by
      have h1 : A - x ≠ 0 := by linarith
      have h2 : A - x₀ ≠ 0 := by linarith
      have h1' : x - A ≠ 0 := by linarith
      have h2' : x₀ - A ≠ 0 := by linarith
      have heq : (A - x)⁻¹ - (A - x₀)⁻¹ = (x - x₀) / ((x - A) * (x₀ - A)) := by
        rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ h1 h2,
          div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1' h2')]; ring
      rw [heq, abs_div, abs_mul, abs_of_pos (by linarith : 0 < x - A), abs_of_pos (by linarith : 0 < x₀ - A)]
      have hxA : d ≤ x - A := by linarith [hBx, hAB]
      have hx0A : d ≤ x₀ - A := by dsimp only [d]; linarith
      have hden : d ^ 2 ≤ (x - A) * (x₀ - A) := by nlinarith
      calc |x - x₀| / ((x - A) * (x₀ - A)) ≤ |x - x₀| / d ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hd) hden
        _ = (1 / d ^ 2) * |x - x₀| := by ring
    have hint_sub : ∀ u : ℝ, B < u → RIntegrable (fun t => (1 - F.cdf t) / (t - u) ^ 2) A B := fun u hBu => by
      have hinv_c : ContinuousOn (fun t : ℝ => ((t - u) ^ 2)⁻¹) (Set.Icc A B) :=
        ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht =>
          ne_of_gt (sq_pos_of_neg (show t - u < 0 by linarith [ht.2, hBu]))
      have h1 := hasRInt_rInt (rIntegrable_of_continuousOn hAB hinv_c)
      have h2 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hAB (F.mono.monotoneOn _) hinv_c)
      exact ⟨_, hasRInt_congr hAB (fun t _ => by rw [div_eq_mul_inv]; ring) (hasRInt_sub h1 h2)⟩
    have hsub_r := hasRInt_sub (hasRInt_rInt (hint_sub x hBx_lt)) (hasRInt_rInt (hint_sub x₀ hB2))
    have hint_bd : |rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2) - rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2)| ≤
        ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| * (B - A) := by
      refine abs_hasRInt_le_const hAB hsub_r fun t ht => ?_
      have h1 : t - x ≠ 0 := by linarith [ht.2]
      have h2 : t - x₀ ≠ 0 := by linarith [ht.2]
      have h1' : x - t ≠ 0 := by linarith [ht.2]
      have h2' : x₀ - t ≠ 0 := by linarith [ht.2]
      have heq : (1 - F.cdf t) / (t - x) ^ 2 - (1 - F.cdf t) / (t - x₀) ^ 2 =
          (1 - F.cdf t) * ((x₀ - x) * ((x - t) + (x₀ - t)) / ((x - t) ^ 2 * (x₀ - t) ^ 2)) := by
        rw [div_sub_div _ _ (pow_ne_zero 2 h1) (pow_ne_zero 2 h2), ← mul_div_assoc,
          div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2))
            (mul_ne_zero (pow_ne_zero 2 h1') (pow_ne_zero 2 h2'))]; ring
      have hden_pos : 0 < (x - t) ^ 2 * (x₀ - t) ^ 2 :=
        mul_pos (sq_pos_of_pos (by linarith [ht.2])) (sq_pos_of_pos (by linarith [ht.2]))
      rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr (F.cdf_le_one t)), abs_div, abs_mul, abs_sub_comm x₀ x,
        abs_of_pos (by linarith [ht.2] : 0 < (x - t) + (x₀ - t)), abs_of_pos hden_pos]
      have hF1 : 1 - F.cdf t ≤ 1 := by linarith [F.cdf_nonneg t]
      have hsum_le : (x - t) + (x₀ - t) ≤ (x₀ + 1 - A) * 2 := by linarith [ht.1, (abs_lt.mp hx1).2]
      have hden_ge : d ^ 4 ≤ (x - t) ^ 2 * (x₀ - t) ^ 2 := by
        have hxt : d ^ 2 ≤ (x - t) ^ 2 := by nlinarith [ht.2]
        have hx0t : d ^ 2 ≤ (x₀ - t) ^ 2 := by dsimp only [d]; nlinarith [ht.2]
        have := mul_le_mul hxt hx0t (sq_nonneg d) (sq_nonneg (x - t))
        linarith [show d ^ 2 * d ^ 2 = d ^ 4 by ring]
      have hfrac : |x - x₀| * ((x - t) + (x₀ - t)) / ((x - t) ^ 2 * (x₀ - t) ^ 2) ≤
          ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| := by
        calc |x - x₀| * ((x - t) + (x₀ - t)) / ((x - t) ^ 2 * (x₀ - t) ^ 2)
            ≤ |x - x₀| * ((x₀ + 1 - A) * 2) / d ^ 4 :=
              div_le_div₀ (by positivity [show 0 < x₀ + 1 - A by linarith])
                (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)) (by positivity) hden_ge
          _ = ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| := by ring
      calc (1 - F.cdf t) * (|x - x₀| * ((x - t) + (x₀ - t)) / ((x - t) ^ 2 * (x₀ - t) ^ 2))
          ≤ 1 * (((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀|) :=
            mul_le_mul hF1 hfrac (div_nonneg (mul_nonneg (abs_nonneg _) (by linarith [ht.2])) hden_pos.le) zero_le_one
        _ = ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| := one_mul _
    have htri : |((A - x)⁻¹ - rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2)) -
        ((A - x₀)⁻¹ - rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2))| ≤
        |(A - x)⁻¹ - (A - x₀)⁻¹| + |rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2) -
          rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2)| := by
      have hrew : ((A - x)⁻¹ - rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2)) -
            ((A - x₀)⁻¹ - rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2)) =
          ((A - x)⁻¹ - (A - x₀)⁻¹) + -(rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2) -
            rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2)) := by ring
      rw [hrew]; have := abs_add_le ((A - x)⁻¹ - (A - x₀)⁻¹)
        (-(rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2) - rInt A B (fun t => (1 - F.cdf t) / (t - x₀) ^ 2)))
      rwa [abs_neg] at this
    have hlt_eps : |x - x₀| * (L_K * (B - A + 1) + 1) < ε :=
      (lt_div_iff₀ (by positivity [sub_nonneg.mpr hAB])).mp (hx_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hcomb_bd : (1 / d ^ 2) * |x - x₀| + ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| * (B - A) ≤
        |x - x₀| * (L_K * (B - A + 1) + 1) := by
      have hcoeff : 1 / d ^ 2 + ((x₀ + 1 - A) * 2 / d ^ 4) * (B - A) ≤ L_K * (B - A + 1) + 1 := by
        dsimp only [L_K]
        have h1 : 0 ≤ (x₀ + 1 - A) * 2 / d ^ 4 := div_nonneg (by linarith) (by positivity)
        have h2 : 0 ≤ (1 : ℝ) / d ^ 2 := by positivity
        have h3 : 0 ≤ B - A := sub_nonneg.mpr hAB
        nlinarith
      calc (1 / d ^ 2) * |x - x₀| + ((x₀ + 1 - A) * 2 / d ^ 4) * |x - x₀| * (B - A)
          = |x - x₀| * (1 / d ^ 2 + ((x₀ + 1 - A) * 2 / d ^ 4) * (B - A)) := by ring
        _ ≤ |x - x₀| * (L_K * (B - A + 1) + 1) := mul_le_mul_of_nonneg_left hcoeff (abs_nonneg _)
    linarith
  · set B : ℝ := sSup F.support + 1
    have hB1 : sSup F.support < B := by dsimp only [B]; linarith
    have hAB : A ≤ B := by
      obtain ⟨s₀, hs₀⟩ := F.support_nonempty
      exact (hA.trans_le (csInf_le hbdd_below hs₀)).le.trans ((le_csSup hbdd_above hs₀).trans_lt hB1).le
    have hdom : Tendsto (fun x : ℝ => (1 + (B - A)) * (x - B)⁻¹) atTop (𝓝 0) := by
      have hsh : Tendsto (fun x : ℝ => x - B) atTop atTop := by
        have hrew : (fun x : ℝ => x - B) = fun x => x + (-B) := by ext x; ring
        rw [hrew]; exact tendsto_id.atTop_add tendsto_const_nhds
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsh).const_mul (1 + (B - A))
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (B + 1)] with x hx
    rw [Real.norm_eq_abs, F.stieltjesReal_compact_formula hbdd_above hbdd_below hA hB1 (by linarith)]
    have hinv_c : ContinuousOn (fun t : ℝ => ((t - x) ^ 2)⁻¹) (Set.Icc A B) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun t ht =>
        ne_of_gt (sq_pos_of_neg (show t - x < 0 by linarith [ht.2, hx]))
    have hint : RIntegrable (fun t => (1 - F.cdf t) / (t - x) ^ 2) A B := by
      have h1 := hasRInt_rInt (rIntegrable_of_continuousOn hAB hinv_c)
      have h2 := hasRInt_rInt (rIntegrable_mono_mul_continuousOn hAB (F.mono.monotoneOn _) hinv_c)
      exact ⟨_, hasRInt_congr hAB (fun t _ => by rw [div_eq_mul_inv]; ring) (hasRInt_sub h1 h2)⟩
    have h1 : |(A - x)⁻¹| ≤ (x - B)⁻¹ := by
      rw [abs_inv, abs_of_neg (by linarith), show -(A - x) = x - A by ring]
      exact inv_anti₀ (by linarith) (by linarith)
    have h2 : |rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2)| ≤ (B - A) * (x - B)⁻¹ := by
      have hbd := abs_hasRInt_le_const hAB (hasRInt_rInt hint) fun t ht => by
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (F.cdf_le_one t)) (sq_nonneg _))]
        have hsq : (x - B) ^ 2 ≤ (t - x) ^ 2 := by nlinarith [ht.2]
        calc (1 - F.cdf t) / (t - x) ^ 2 ≤ 1 / (x - B) ^ 2 :=
              div_le_div₀ zero_le_one (by linarith [F.cdf_nonneg t]) (sq_pos_of_pos (by linarith)) hsq
          _ ≤ 1 / (x - B) := div_le_div_of_nonneg_left zero_le_one (by linarith) (by nlinarith)
      simpa [one_div, mul_comm] using hbd
    have htri := abs_sub (A - x)⁻¹ (rInt A B (fun t => (1 - F.cdf t) / (t - x) ^ 2))
    linarith

/-- Real-axis equation: if `x > sSup ν.support` and `t := -ν.stieltjesReal x / (β φ)` satisfies
`t * W ≤ c < 1`, then `x = zZero(t)`. -/
lemma effectiveBulkLaw_stieltjesReal_eq_zZero {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β x c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (hx : sSup (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support < x)
    (hc₀ : c₀ < 1)
    (htW : ∀ b g, (-(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal x / (β * φ)) *
      fWeight M c α G β b g ≤ c₀) :
    x = zZero p (fWeight M c α G β) φ β
      (-(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal x / (β * φ)) := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  let ν := effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ
  have hbdd := (effectiveBulkLaw_support_bounded M p c α φ β G hp hp_sum hφ hβ).1
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  set s₀ : ℝ := ν.stieltjesReal x
  have hs₀_neg : s₀ < 0 := ν.stieltjesReal_neg hbdd hx
  set t : ℝ := -s₀ / a
  have ht_pos : 0 < t := div_pos (neg_pos.mpr hs₀_neg) ha
  have hs₀_eq : s₀ = -(a * t) := by dsimp only [t]; field_simp [ha.ne']
  -- Pass η → 0⁺ in Re(1 + ⟨x, η⟩ * S(x + iη)) = φ * Re(cmixExpect p (S W / (a + S W)))
  have hlim_s := ν.tendsto_stieltjes_real hbdd hx
  have hlhs : Tendsto (fun η : ℝ => (1 + Cx.mk x η * ν.stieltjes ⟨x, η⟩).re) (𝓝[>] 0) (𝓝 (1 + x * s₀)) := by
    have hrew : (fun η : ℝ => (1 + Cx.mk x η * ν.stieltjes ⟨x, η⟩).re) =
        fun η => 1 + (x * (ν.stieltjes ⟨x, η⟩).re - η * (ν.stieltjes ⟨x, η⟩).im) := funext fun η => by
      simp [Cx.add_re, Cx.mul_re]
    rw [hrew]
    have hη0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hlim_s.1).sub (hη0.mul hlim_s.2))
  have hrhs : Tendsto (fun η : ℝ => φ * mixExpect p (fun b g =>
      ((ν.stieltjes ⟨x, η⟩ * Cx.ofReal (W b g)) /
        (Cx.ofReal a + ν.stieltjes ⟨x, η⟩ * Cx.ofReal (W b g))).re))
      (𝓝[>] 0) (𝓝 (φ * mixExpect p (fun b g => -(t * W b g / (1 - t * W b g))))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1c : 0 < 1 - c₀ := sub_pos.mpr hc₀
    set δ : ℝ := min (a * (1 - c₀) / 4) (ε * a * (1 - c₀) ^ 2 / (8 * φ))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hre_ev := (Metric.tendsto_nhds.mp hlim_s.1) (δ / 2) (by positivity)
    have him_ev := (Metric.tendsto_nhds.mp hlim_s.2) (δ / 2) (by positivity)
    filter_upwards [self_mem_nhdsWithin, hre_ev, him_ev] with η hη hre_d him_d
    have hη_pos : 0 < η := hη
    set s := ν.stieltjes ⟨x, η⟩
    have hs_im : 0 < s.im := ν.stieltjes_im_pos hη_pos
    have hs_dist : (s - Cx.ofReal s₀).abs < δ := by
      have h1 : |s.re - s₀| < δ / 2 := by simpa [Real.dist_eq] using hre_d
      have h2 : |s.im| < δ / 2 := by simpa [Real.dist_eq, sub_zero] using him_d
      have htri : (s - Cx.ofReal s₀).abs ≤ |s.re - s₀| + |s.im| := by
        rw [Cx.abs, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
        unfold Cx.normSq; simp only [Cx.sub_re, Cx.sub_im, Cx.ofReal_re, Cx.ofReal_im, sub_zero]
        nlinarith [sq_abs (s.re - s₀), sq_abs s.im, abs_nonneg (s.re - s₀), abs_nonneg s.im]
      linarith
    have hden_ge : ∀ b g, a * (1 - c₀) / 2 ≤ (Cx.ofReal a + s * Cx.ofReal (W b g)).abs := fun b g => by
      have h0 : a * (1 - c₀) ≤ (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)).abs := by
        rw [← Cx.ofReal_mul, ← Cx.ofReal_add, Cx.abs_ofReal, hs₀_eq]
        have hpos : a * (1 - c₀) ≤ a + -(a * t) * W b g := by nlinarith [htW b g]
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) hpos)]; exact hpos
      have hdiff : ((Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)) - (Cx.ofReal a + s * Cx.ofReal (W b g))).abs ≤
          a * (1 - c₀) / 4 := by
        have hrew : (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)) - (Cx.ofReal a + s * Cx.ofReal (W b g)) =
            -(s - Cx.ofReal s₀) * Cx.ofReal (W b g) := by ring
        rw [hrew, Cx.abs_mul, Cx.abs_neg, Cx.abs_ofReal, abs_of_nonneg (hW0 b g)]
        calc (s - Cx.ofReal s₀).abs * W b g ≤ (a * (1 - c₀) / 4) * 1 :=
              mul_le_mul (hs_dist.le.trans (min_le_left _ _)) (hW1 b g) (hW0 b g) (by positivity)
          _ = a * (1 - c₀) / 4 := mul_one _
      have h1c_pos : 0 < a * (1 - c₀) := mul_pos ha h1c
      linarith [Cx.abs_sub_abs_le (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)) (Cx.ofReal a + s * Cx.ofReal (W b g))]
    have hpt_diff : ∀ b g, |((s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))).re -
        (-(t * W b g / (1 - t * W b g)))| ≤ 2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2) := fun b g => by
      have hne1 : Cx.ofReal a + s * Cx.ofReal (W b g) ≠ 0 :=
        Cx.abs_eq_zero.not.mp (ne_of_gt (lt_of_lt_of_le (by positivity) (hden_ge b g)))
      have hne2 : Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g) ≠ 0 := fun h0 => by
        have := congrArg Cx.re h0; simp only [Cx.add_re, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, mul_zero,
          sub_zero, Cx.zero_re] at this
        rw [hs₀_eq] at this; nlinarith [htW b g]
      have hreal_val : Cx.ofReal (-(t * W b g / (1 - t * W b g))) =
          (Cx.ofReal s₀ * Cx.ofReal (W b g)) / (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)) := by
        rw [← Cx.ofReal_mul, ← Cx.ofReal_add, ← Cx.ofReal_div]; congr 1
        rw [hs₀_eq]
        have hd : 1 - t * W b g ≠ 0 := ne_of_gt (by linarith [htW b g])
        have hd2 : a + -(a * t) * W b g ≠ 0 := ne_of_gt (by nlinarith [htW b g])
        rw [← neg_div, div_eq_div_iff hd hd2]; ring
      have hdiff_cx : (s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g)) -
          Cx.ofReal (-(t * W b g / (1 - t * W b g))) =
          Cx.ofReal a * Cx.ofReal (W b g) * (s - Cx.ofReal s₀) /
          ((Cx.ofReal a + s * Cx.ofReal (W b g)) * (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g))) := by
        rw [hreal_val, div_sub_div _ _ hne1 hne2,
          div_eq_div_iff (mul_ne_zero hne1 hne2) (mul_ne_zero hne1 hne2)]; ring
      rw [← Cx.ofReal_re (-(t * W b g / (1 - t * W b g))), ← Cx.sub_re, hdiff_cx]
      refine (Cx.abs_re_le _).trans ?_
      rw [Cx.abs_div, Cx.abs_mul, Cx.abs_mul, Cx.abs_ofReal, Cx.abs_ofReal, abs_of_pos ha,
        abs_of_nonneg (hW0 b g), Cx.abs_mul]
      have hnum : a * W b g * (s - Cx.ofReal s₀).abs ≤ a * (s - Cx.ofReal s₀).abs :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha.le (hW1 b g)) (Cx.abs_nonneg _)
      have hden0 : a * (1 - c₀) ≤ (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)).abs := by
        rw [← Cx.ofReal_mul, ← Cx.ofReal_add, Cx.abs_ofReal, hs₀_eq]
        have hpos : a * (1 - c₀) ≤ a + -(a * t) * W b g := by nlinarith [htW b g]
        rw [abs_of_pos (lt_of_lt_of_le (by positivity) hpos)]; exact hpos
      have hden_prod : (a * (1 - c₀) / 2) * (a * (1 - c₀)) ≤
          (Cx.ofReal a + s * Cx.ofReal (W b g)).abs * (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)).abs :=
        mul_le_mul (hden_ge b g) hden0 (by positivity) (Cx.abs_nonneg _)
      calc a * W b g * (s - Cx.ofReal s₀).abs /
              ((Cx.ofReal a + s * Cx.ofReal (W b g)).abs * (Cx.ofReal a + Cx.ofReal s₀ * Cx.ofReal (W b g)).abs)
          ≤ a * (s - Cx.ofReal s₀).abs / ((a * (1 - c₀) / 2) * (a * (1 - c₀))) :=
            div_le_div₀ (by positivity [Cx.abs_nonneg (s - Cx.ofReal s₀)]) hnum (by positivity) hden_prod
        _ = 2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2) := by field_simp [ha.ne', h1c.ne']
    have hpg_lhs : ∀ b, PolyGrowth (C + k) (fun g => ((s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))).re) := fun b => by
      have hd_c : Continuous (fun g => (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq) := by
        have heq : (fun g => (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq) =
            fun g => (a + s.re * W b g) ^ 2 + (s.im * W b g) ^ 2 := by ext g; unfold Cx.normSq; simp
        rw [heq]; exact ((continuous_const.add (continuous_const.mul (hWc b))).pow 2).add ((continuous_const.mul (hWc b)).pow 2)
      have hd_ne : ∀ g, (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq ≠ 0 := fun g =>
        (Cx.normSq_pos (Cx.abs_eq_zero.not.mp (ne_of_gt (lt_of_lt_of_le (by positivity) (hden_ge b g))))).ne'
      have hc : Continuous (fun g => ((s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))).re) := by
        have heq : (fun g => ((s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))).re) =
            fun g => ((s.re * W b g) * (a + s.re * W b g) + (s.im * W b g) * (s.im * W b g)) /
              (Cx.ofReal a + s * Cx.ofReal (W b g)).normSq := funext fun g => by rw [Cx.div_re]; simp
        rw [heq]
        exact (((continuous_const.mul (hWc b)).mul (continuous_const.add (continuous_const.mul (hWc b)))).add
          ((continuous_const.mul (hWc b)).mul (continuous_const.mul (hWc b)))).div hd_c hd_ne
      exact polyGrowth_of_bounded (M := s.abs / (a * (1 - c₀) / 2)) hc (by positivity [Cx.abs_nonneg s]) fun g => by
        refine (Cx.abs_re_le _).trans ?_
        rw [Cx.abs_div, Cx.abs_mul, Cx.abs_ofReal, abs_of_nonneg (hW0 b g)]
        exact div_le_div₀ (Cx.abs_nonneg s) (by nlinarith [hW1 b g, Cx.abs_nonneg s]) (by positivity) (hden_ge b g)
    have hpg_rhs : ∀ b, PolyGrowth (C + k) (fun g => -(t * W b g / (1 - t * W b g))) := fun b =>
      polyGrowth_neg (polyGrowth_real_bTerm hWc hW0 hW1 ht_pos.le hc₀ htW b)
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hφ, ← mixExpect_sub hpg_lhs hpg_rhs]
    have hM := mixExpect_mono hp (fun b => polyGrowth_sub (hpg_lhs b) (hpg_rhs b))
      (fun _ => polyGrowth_const (2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2)))
      fun b g => (le_abs_self _).trans (hpt_diff b g)
    have hM_neg := mixExpect_mono hp (fun _ => polyGrowth_const (-(2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2))))
      (fun b => polyGrowth_sub (hpg_lhs b) (hpg_rhs b))
      fun b g => by linarith [(abs_le.mp (hpt_diff b g)).1]
    rw [mixExpect_const (C := C) hp_sum] at hM hM_neg
    have habs_E : |mixExpect p (fun b g => ((s * Cx.ofReal (W b g)) / (Cx.ofReal a + s * Cx.ofReal (W b g))).re -
        -(t * W b g / (1 - t * W b g)))| ≤ 2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2) :=
      abs_le.mpr ⟨hM_neg, hM⟩
    have hlt_eps : φ * (2 * δ / (a * (1 - c₀) ^ 2)) < ε := by
      have h1 : δ ≤ ε * a * (1 - c₀) ^ 2 / (8 * φ) := min_le_right _ _
      calc φ * (2 * δ / (a * (1 - c₀) ^ 2)) ≤ φ * (2 * (ε * a * (1 - c₀) ^ 2 / (8 * φ)) / (a * (1 - c₀) ^ 2)) := by gcongr
        _ = ε / 4 := by field_simp [hφ.ne', ha.ne', h1c.ne']; ring
        _ < ε := by linarith
    have hstrict : φ * (2 * (s - Cx.ofReal s₀).abs / (a * (1 - c₀) ^ 2)) < φ * (2 * δ / (a * (1 - c₀) ^ 2)) := by
      gcongr
    exact (mul_le_mul_of_nonneg_left habs_E hφ.le).trans_lt (hstrict.trans hlt_eps)
  -- Equate limits via effectiveBulkLaw_isEffectiveBulkLaw
  have hcongr : Tendsto (fun η : ℝ => (1 + Cx.mk x η * ν.stieltjes ⟨x, η⟩).re) (𝓝[>] 0)
      (𝓝 (φ * mixExpect p (fun b g => -(t * W b g / (1 - t * W b g))))) := by
    refine hrhs.congr' (eventually_nhdsWithin_of_forall fun η hη => ?_)
    have heff := effectiveBulkLaw_isEffectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ ⟨x, η⟩ (Set.mem_Ioi.mp hη)
    rw [← cmixExpect_eq_sum] at heff
    have hre := congrArg Cx.re heff
    simpa only [cmixExpect, Cx.mul_re, Cx.ofReal_re, Cx.ofReal_im, zero_mul, sub_zero, a, W, ν] using hre.symm
  have hreal_eq := tendsto_nhds_unique hlhs hcongr
  have hneg_pull : mixExpect p (fun b g => -(t * W b g / (1 - t * W b g))) =
      -t * mixExpect p (fun b g => W b g / (1 - t * W b g)) := by
    rw [← mixExpect_const_mul (-t) (polyGrowth_real_weight_ratio hWc hW0 hW1 hc₀ htW)]
    exact mixExpect_congr fun b g => by ring
  rw [hneg_pull, hs₀_eq] at hreal_eq
  unfold zZero
  have h1 : a * t * x = 1 + φ * t * mixExpect p (fun b g => W b g / (1 - t * W b g)) := by linarith
  have hat_ne : a * t ≠ 0 := by positivity
  calc x = (a * t * x) / (a * t) := by field_simp [hat_ne]
    _ = (1 + φ * t * mixExpect p (fun b g => W b g / (1 - t * W b g))) / (a * t) := by rw [h1]
    _ = (β * φ * t)⁻¹ + β⁻¹ * mixExpect p (fun b g => W b g / (1 - t * W b g)) := by
        dsimp only [a]; field_simp [hβ.ne', hφ.ne', ht_pos.ne']

/-- IVT upper bound: if `bFunc(t₂) > 1` with `t₂ * W ≤ c₀ < 1`, then EVERY `x > sSup ν.support`
satisfies `-ν.stieltjesReal x / (β φ) < t₂`. -/
lemma effectiveBulkLaw_t_lt_of_bFunc_gt_one {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β t₂ c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (ht₂ : 0 < t₂) (hc₀ : c₀ < 1) (htW : ∀ b g, t₂ * fWeight M c α G β b g ≤ c₀)
    (hB : 1 < bFunc p (fWeight M c α G β) φ t₂) :
    ∀ x : ℝ, sSup (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support < x →
      -(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal x / (β * φ) < t₂ := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  let ν := effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ
  have hbdd := effectiveBulkLaw_support_bounded M p c α φ β G hp hp_sum hφ hβ
  have hst_ct := ν.stieltjesReal_continuousOn_and_tendsto hbdd.1 hbdd.2
  let tFn : ℝ → ℝ := fun u => -ν.stieltjesReal u / (β * φ)
  have htFn_cont : ContinuousOn tFn (Set.Ioi (sSup ν.support)) :=
    hst_ct.1.neg.div_const (β * φ)
  have htFn_zero : Tendsto tFn atTop (𝓝 0) := by
    simpa [tFn] using hst_ct.2.neg.div_const (β * φ)
  intro x₀ hx₀
  by_contra hge
  push_neg at hge
  -- Pick X_big > x₀ with tFn X_big < t₂ / 2
  have hev := (Metric.tendsto_atTop.mp htFn_zero) (t₂ / 2) (by positivity)
  obtain ⟨X₀, hX₀⟩ := hev
  set X_big : ℝ := max (x₀ + 1) (X₀ + 1)
  have hX_gt : x₀ < X_big := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hX_val : tFn X_big < t₂ / 2 := by
    have h1 := hX₀ X_big ((by linarith : X₀ ≤ X₀ + 1).trans (le_max_right _ _))
    rw [Real.dist_eq, sub_zero] at h1; linarith [(abs_lt.mp h1).2]
  -- By IVT on [x₀, X_big], find x₂ with tFn x₂ = t₂
  have hsub1 : Set.Icc x₀ X_big ⊆ Set.Ioi (sSup ν.support) := fun u hu => hx₀.trans_le hu.1
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc' hX_gt.le (htFn_cont.mono hsub1) ⟨by linarith, hge⟩
  have hx₂_gt : sSup ν.support < x₂ := hsub1 hx₂_mem
  have hx₂_t : -(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal x₂ / (β * φ) = t₂ := hx₂_eq
  have hx₂_z0 : x₂ = zZero p W φ β t₂ := by
    have h := effectiveBulkLaw_stieltjesReal_eq_zZero M p c α φ β x₂ c₀ G hp hp_sum hφ hβ hx₂_gt hc₀
      (by simpa only [hx₂_t] using htW)
    simpa only [hx₂_t] using h
  -- Pick t₁ ∈ [t₂ / 2, t₂) close enough to t₂ that φ E[(t₁ W/(1-t₁W)) (t₂ W/(1-t₂W))] > 1
  have h1c : 0 < 1 - c₀ := sub_pos.mpr hc₀
  set δ : ℝ := (bFunc p W φ t₂ - 1) * (1 - c₀) ^ 3 / (2 * φ * t₂ + 1)
  have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hB) (pow_pos h1c 3)) (by positivity)
  set t₁ : ℝ := max (t₂ / 2) (t₂ - δ)
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have ht₁_lt : t₁ < t₂ := max_lt (by linarith) (by linarith)
  have ht₂_sub_t₁ : t₂ - t₁ ≤ δ := by linarith [le_max_right (t₂ / 2) (t₂ - δ)]
  have htW₁ : ∀ b g, t₁ * W b g ≤ c₀ := fun b g => (mul_le_mul_of_nonneg_right ht₁_lt.le (hW0 b g)).trans (htW b g)
  have hcross_gt1 : 1 < φ * mixExpect p (fun b g => (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g))) := by
    have hpg1 := polyGrowth_real_bTerm hWc hW0 hW1 ht₁_pos.le hc₀ htW₁
    have hpg2 := polyGrowth_real_bTerm hWc hW0 hW1 ht₂.le hc₀ htW
    have hpg2_sq : ∀ b, PolyGrowth (C + k) (fun g => (t₂ * W b g / (1 - t₂ * W b g)) ^ 2) := fun b => by
      have h1 := polyGrowth_mul (hpg2 b) (hpg2 b)
      convert h1 using 1; ext g; rw [sq]
    have hdiff_le : mixExpect p (fun b g => (t₂ * W b g / (1 - t₂ * W b g)) ^ 2) -
        mixExpect p (fun b g => (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g))) ≤
        t₂ * δ / (1 - c₀) ^ 3 := by
      rw [← mixExpect_sub hpg2_sq (fun b => polyGrowth_mul (hpg1 b) (hpg2 b))]
      have hmono := mixExpect_mono hp
        (fun b => polyGrowth_sub (hpg2_sq b) (polyGrowth_mul (hpg1 b) (hpg2 b)))
        (fun _ => polyGrowth_const (t₂ * δ / (1 - c₀) ^ 3)) fun b g => by
          have hd1 : 0 < 1 - t₁ * W b g := by linarith [htW₁ b g]
          have hd2 : 0 < 1 - t₂ * W b g := by linarith [htW b g]
          have heq : (t₂ * W b g / (1 - t₂ * W b g)) ^ 2 -
              (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g)) =
              (t₂ * W b g ^ 2 * (t₂ - t₁)) / ((1 - t₁ * W b g) * (1 - t₂ * W b g) ^ 2) := by
            rw [div_pow, div_mul_div_comm, div_sub_div _ _ (pow_ne_zero 2 hd2.ne') (mul_ne_zero hd1.ne' hd2.ne'),
              div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hd2.ne') (mul_ne_zero hd1.ne' hd2.ne'))
                (mul_ne_zero hd1.ne' (pow_ne_zero 2 hd2.ne'))]; ring
          change (t₂ * W b g / (1 - t₂ * W b g)) ^ 2 -
              (t₁ * W b g / (1 - t₁ * W b g)) * (t₂ * W b g / (1 - t₂ * W b g)) ≤ _
          rw [heq]
          have hnum : t₂ * W b g ^ 2 * (t₂ - t₁) ≤ t₂ * δ := by
            have hW2 : W b g ^ 2 ≤ 1 := by nlinarith [hW0 b g, hW1 b g]
            have h1 : t₂ * W b g ^ 2 ≤ t₂ := by nlinarith
            nlinarith [sub_pos.mpr ht₁_lt]
          have hden : (1 - c₀) ^ 3 ≤ (1 - t₁ * W b g) * (1 - t₂ * W b g) ^ 2 := by
            have h1 : 1 - c₀ ≤ 1 - t₁ * W b g := by linarith [htW₁ b g]
            have h2 : (1 - c₀) ^ 2 ≤ (1 - t₂ * W b g) ^ 2 := pow_le_pow_left₀ h1c.le (by linarith [htW b g]) 2
            have h3 := mul_le_mul h1 h2 (sq_nonneg (1 - c₀)) hd1.le
            linarith [show (1 - c₀) * (1 - c₀) ^ 2 = (1 - c₀) ^ 3 by ring]
          exact div_le_div₀ (by positivity) hnum (pow_pos h1c 3) hden
      rwa [mixExpect_const (C := C) hp_sum] at hmono
    have hmul : φ * (t₂ * δ / (1 - c₀) ^ 3) < (bFunc p W φ t₂ - 1) / 2 := by
      dsimp only [δ]
      have hrew : φ * (t₂ * ((bFunc p W φ t₂ - 1) * (1 - c₀) ^ 3 / (2 * φ * t₂ + 1)) / (1 - c₀) ^ 3) =
          (φ * t₂) * (bFunc p W φ t₂ - 1) / (2 * φ * t₂ + 1) := by
        field_simp [(pow_pos h1c 3).ne', show 2 * φ * t₂ + 1 ≠ 0 by positivity]
      rw [hrew, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [sub_pos.mpr hB]
    have hφdiff := mul_le_mul_of_nonneg_left hdiff_le hφ.le
    rw [mul_sub] at hφdiff
    unfold bFunc at hmul hB
    linarith
  -- Hence zZero(t₁) < zZero(t₂) = x₂!
  have hz1_lt_x2 : zZero p W φ β t₁ < x₂ := by
    rw [hx₂_z0]
    have hdiff := zZero_diff_formula (p := p) hWc hW0 hW1 hφ hβ ht₁_pos ht₂ hc₀ htW₁ htW
    have hpos_f : 0 < (t₂ - t₁) / (β * φ * t₁ * t₂) := div_pos (sub_pos.mpr ht₁_lt) (by positivity)
    nlinarith
  -- Yet by IVT on [x₂, X_big], there exists x₁ ∈ [x₂, X_big] with tFn x₁ = t₁, giving x₁ = zZero(t₁) < x₂!
  have hsub2 : Set.Icc x₂ X_big ⊆ Set.Ioi (sSup ν.support) := fun u hu => hx₂_gt.trans_le hu.1
  have ht₁_mem : t₁ ∈ Set.Icc (tFn X_big) (tFn x₂) :=
    ⟨by linarith [le_max_left (t₂ / 2) (t₂ - δ), hX_val], by linarith [hx₂_eq, ht₁_lt]⟩
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc' hx₂_mem.2 (htFn_cont.mono hsub2) ht₁_mem
  have hx₁_t : -(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal x₁ / (β * φ) = t₁ := hx₁_eq
  have hx₁_z0 : x₁ = zZero p W φ β t₁ := by
    have h := effectiveBulkLaw_stieltjesReal_eq_zZero M p c α φ β x₁ c₀ G hp hp_sum hφ hβ (hsub2 hx₁_mem) hc₀
      (by simpa only [hx₁_t] using htW₁)
    simpa only [hx₁_t] using h
  linarith [hx₁_mem.1]

/-- Exact determinant factorization on `(sSup ν.support, ∞)`:
`z ∈ O_M(β, G) ↔ det(I_q - (φ t) • Δ^M(t)) = 0` where `t = -S_ν(z) / (β φ)`. -/
lemma mem_effectiveRightOutliers_iff_det_delta {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β z c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (hz : sSup (effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).support < z)
    (hc₀ : c₀ < 1)
    (htW : ∀ b g, (-(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal z / (β * φ)) *
      fWeight M c α G β b g ≤ c₀) :
    z ∈ effectiveRightOutliers M p c α φ β G hp hp_sum hφ hβ ↔
      Matrix.det ((1 : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) -
        (φ * (-(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal z / (β * φ))) •
          deltaMatrix M p c α G β (-(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal z / (β * φ))) = 0 := by
  let W := fWeight M c α G β
  have hWc := continuous_fWeight M c α G β
  have hW0 := fWeight_nonneg M c α G β
  have hW1 := fWeight_le_one M c α G β
  let ν := effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ
  have hbdd := (effectiveBulkLaw_support_bounded M p c α φ β G hp hp_sum hφ hβ).1
  set a : ℝ := β * φ
  have ha : 0 < a := mul_pos hβ hφ
  set s : ℝ := ν.stieltjesReal z
  have hs_neg : s < 0 := ν.stieltjesReal_neg hbdd hz
  set t : ℝ := -s / a
  have ht : 0 < t := div_pos (neg_pos.mpr hs_neg) ha
  have hs_eq : s = -(a * t) := by dsimp only [t]; field_simp [ha.ne']
  have hz_eq : z = zZero p W φ β t :=
    effectiveBulkLaw_stieltjesReal_eq_zZero M p c α φ β z c₀ G hp hp_sum hφ hβ hz hc₀ htW
  -- Matrix identity: z • 1 - FMatrixOf z = (β φ t)⁻¹ • (1 - (φ t) • deltaMatrix t)
  have hmat : z • (1 : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) - FMatrixOf M p c α φ β G ν z =
      (β * φ * t)⁻¹ • ((1 : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) - (φ * t) • deltaMatrix M p c α G β t) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, FMatrixOf, deltaMatrix]
    have hpg_r := polyGrowth_real_weight_ratio hWc hW0 hW1 hc₀ htW
    have hpg_F : ∀ b, PolyGrowth (C + k) (fun g =>
        (W b g / (1 - t * W b g)) * (g i * g j +
          Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
          β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) := fun b => by
      have hc1 : PolyGrowth (C + k) (fun g : Fin (C + k) → ℝ => g i) := polyGrowth_coord i
      have hc2 : PolyGrowth (C + k) (fun g : Fin (C + k) → ℝ => g j) := polyGrowth_coord j
      have hquad : PolyGrowth (C + k) (fun g : Fin (C + k) → ℝ =>
          g i * g j + Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
          β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)) :=
        polyGrowth_add (polyGrowth_add (polyGrowth_mul hc1 hc2)
          (polyGrowth_const_mul _ (polyGrowth_add (polyGrowth_mul hc1 (polyGrowth_const _))
            (polyGrowth_mul (polyGrowth_const _) hc2)))) (polyGrowth_const _)
      exact polyGrowth_mul (hpg_r b) hquad
    have hF_rew : β * φ * ∑ b : Fin k, p b * gaussExpect (C + k) (fun g =>
          (W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b))) =
        β⁻¹ * mixExpect p (fun b g => (W b g / (1 - t * W b g)) * (g i * g j +
          Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
          β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) := by
      unfold mixExpect
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hrew_l : β * φ * (p b * gaussExpect (C + k) (fun g =>
          (W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b)))) =
        p b * (β * φ * gaussExpect (C + k) (fun g =>
          (W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b)))) := by ring
      have hrew_r : β⁻¹ * (p b * gaussExpect (C + k) (fun g =>
          (W b g / (1 - t * W b g)) * (g i * g j +
            Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
            β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)))) =
        p b * (β⁻¹ * gaussExpect (C + k) (fun g =>
          (W b g / (1 - t * W b g)) * (g i * g j +
            Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
            β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)))) := by ring
      rw [hrew_l, hrew_r]
      congr 1
      have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
      have hsb : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
      have hpt_eq : ∀ g, (β * φ) * ((W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b))) =
          β⁻¹ * ((W b g / (1 - t * W b g)) * (g i * g j +
            Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
            β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) := fun g => by
        have hden_eq : β * φ + s * W b g = β * φ * (1 - t * W b g) := by rw [hs_eq]; dsimp only [a]; ring
        have hcancel : (β * φ) * (W b g / (β * φ + s * W b g)) = W b g / (1 - t * W b g) := by
          rw [hden_eq, mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero hβ.ne' hφ.ne')]
        have hprod : (g i / Real.sqrt β + psdSqrt G i (idxMu b)) * (g j / Real.sqrt β + psdSqrt G j (idxMu b)) =
            β⁻¹ * (g i * g j + Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
              β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)) := by
          have haux : (g i / Real.sqrt β + psdSqrt G i (idxMu b)) * (g j / Real.sqrt β + psdSqrt G j (idxMu b)) =
              (Real.sqrt β ^ 2)⁻¹ * (g i * g j + Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
                Real.sqrt β ^ 2 * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b)) := by
            field_simp [hsb]; ring
          rwa [hsq] at haux
        calc (β * φ) * ((W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
                (g j / Real.sqrt β + psdSqrt G j (idxMu b)))
            = ((β * φ) * (W b g / (β * φ + s * W b g))) *
                ((g i / Real.sqrt β + psdSqrt G i (idxMu b)) * (g j / Real.sqrt β + psdSqrt G j (idxMu b))) := by ring
          _ = (W b g / (1 - t * W b g)) * (β⁻¹ * (g i * g j +
                Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
                β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) := by rw [hcancel, hprod]
          _ = _ := by ring
      have hpg_lhs : PolyGrowth (C + k) (fun g =>
          (W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b))) := by
        have h1 := polyGrowth_const_mul ((β * φ)⁻¹ * β⁻¹) (hpg_F b)
        convert h1 using 1; ext g
        have hmul := congrArg ((β * φ)⁻¹ * ·) (hpt_eq g)
        dsimp only at hmul
        rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hβ.ne' hφ.ne'), one_mul, ← mul_assoc] at hmul
        exact hmul
      rw [← gaussExpect_const_mul (β * φ) hpg_lhs, ← gaussExpect_const_mul β⁻¹ (hpg_F b)]
      exact gaussExpect_congr hpt_eq
    have hD_rew : mixExpect p (fun b g => (W b g / (1 - t * W b g)) *
          (g i * g j - (if i = j then (1 : ℝ) else 0) +
            Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
            β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) =
        mixExpect p (fun b g => (W b g / (1 - t * W b g)) * (g i * g j +
          Real.sqrt β * (g i * psdSqrt G j (idxMu b) + psdSqrt G i (idxMu b) * g j) +
          β * psdSqrt G i (idxMu b) * psdSqrt G j (idxMu b))) -
        (if i = j then (1 : ℝ) else 0) * mixExpect p (fun b g => W b g / (1 - t * W b g)) := by
      rw [← mixExpect_const_mul (if i = j then (1 : ℝ) else 0) hpg_r,
        ← mixExpect_sub hpg_F (fun b => polyGrowth_const_mul _ (hpg_r b))]
      exact mixExpect_congr fun b g => by ring
    change z * (if i = j then 1 else 0) -
        β * φ * ∑ b : Fin k, p b * gaussExpect (C + k) (fun g =>
          (W b g / (β * φ + s * W b g)) * (g i / Real.sqrt β + psdSqrt G i (idxMu b)) *
            (g j / Real.sqrt β + psdSqrt G j (idxMu b))) = _
    rw [hF_rew, hD_rew, hz_eq]
    unfold zZero
    split_ifs <;> field_simp [hβ.ne', hφ.ne', ht.ne'] <;> ring
  unfold effectiveRightOutliers effectiveRightOutliersOf
  simp only [Set.mem_setOf_eq]
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have hpow_ne : ((β * φ * t)⁻¹) ^ (C + k) ≠ 0 := pow_ne_zero _ (inv_ne_zero (by positivity))
  constructor
  · intro h; exact (mul_eq_zero.mp h.1).resolve_left hpow_ne
  · intro h; exact ⟨by rw [h, mul_zero], hbdd, hz⟩

/-- Convenience specialization at `z = zZero(t)` when `bFunc(t₁) < 1` and `0 < t < t₁`. -/
lemma zZero_mem_effectiveRightOutliers_iff {C k : ℕ} (M : Mode) (p : Fin k → ℝ) (c : Fin k → Fin C)
    (α : Fin C) (φ β t t₁ c₀ : ℝ) (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
    (hp : ∀ b, 0 ≤ p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ) (hβ : 0 < β)
    (ht : 0 < t) (htt₁ : t < t₁) (hc₀ : c₀ < 1) (htW : ∀ b g, t₁ * fWeight M c α G β b g ≤ c₀)
    (hB : bFunc p (fWeight M c α G β) φ t₁ < 1) :
    zZero p (fWeight M c α G β) φ β t ∈ effectiveRightOutliers M p c α φ β G hp hp_sum hφ hβ ↔
      Matrix.det ((1 : Matrix (Fin (C + k)) (Fin (C + k)) ℝ) - (φ * t) • deltaMatrix M p c α G β t) = 0 := by
  have hbr := effectiveBulkLaw_branch_id M p c α φ β t t₁ c₀ G hp hp_sum hφ hβ ht htt₁ hc₀ htW hB
  have ht_eq : -(effectiveBulkLaw M p c α φ β G hp hp_sum hφ hβ).stieltjesReal
      (zZero p (fWeight M c α G β) φ β t) / (β * φ) = t := by
    rw [hbr.2]; field_simp [hβ.ne', hφ.ne']
  have htW_t : ∀ b g, t * fWeight M c α G β b g ≤ c₀ := fun b g =>
    (mul_le_mul_of_nonneg_right htt₁.le (fWeight_nonneg M c α G β b g)).trans (htW b g)
  have hiff := mem_effectiveRightOutliers_iff_det_delta M p c α φ β
    (zZero p (fWeight M c α G β) φ β t) c₀ G hp hp_sum hφ hβ hbr.1 hc₀ (by simpa only [ht_eq] using htW_t)
  simpa only [ht_eq] using hiff

end EffectiveBulkTheory

/-! ## Section 8: Shared 2D Cone-Softmax Toolkit and Counterexample A (`disproof_all_four`) -/

section SharedConeTools

/-- Orthogonal similarity preserves determinants. -/
lemma det_conj_orth {n : ℕ} {Q A : Matrix (Fin n) (Fin n) ℝ} (hQ : Qᵀ * Q = 1) :
    Matrix.det (Qᵀ * A * Q) = Matrix.det A := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have hdetQ : Matrix.det Qᵀ * Matrix.det Q = 1 := by
    rw [← Matrix.det_mul, hQ, Matrix.det_one]
  calc Matrix.det Qᵀ * Matrix.det A * Matrix.det Q
      = Matrix.det A * (Matrix.det Qᵀ * Matrix.det Q) := by ring
    _ = Matrix.det A * 1 := by rw [hdetQ]
    _ = Matrix.det A := mul_one _

/-- Universal 2D cone softmax weight `s_m(β, x, y) = (m + e^{-(√3 x - y)/√(2β)} + e^{-(√3 x + y)/√(2β)})⁻¹`. -/
noncomputable def coneSoftmax (m β x y : ℝ) : ℝ :=
  (m + rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) +
    rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β)))⁻¹

lemma coneSoftmax_pos {m β : ℝ} (hm : 0 < m) (x y : ℝ) : 0 < coneSoftmax m β x y := by
  unfold coneSoftmax
  have h1 := rexp_pos (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))
  have h2 := rexp_pos (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
  exact inv_pos.mpr (by linarith)

lemma coneSoftmax_le_inv {m β : ℝ} (hm : 0 < m) (x y : ℝ) : coneSoftmax m β x y ≤ m⁻¹ := by
  unfold coneSoftmax
  have h1 := rexp_pos (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))
  have h2 := rexp_pos (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
  exact inv_anti₀ hm (by linarith)

lemma coneSoftmax_even (m β x y : ℝ) : coneSoftmax m β x (-y) = coneSoftmax m β x y := by
  unfold coneSoftmax
  congr 1
  have h1 : -(Real.sqrt 3 * x - -y) / Real.sqrt (2 * β) = -(Real.sqrt 3 * x + y) / Real.sqrt (2 * β) := by ring
  have h2 : -(Real.sqrt 3 * x + -y) / Real.sqrt (2 * β) = -(Real.sqrt 3 * x - y) / Real.sqrt (2 * β) := by ring
  rw [h1, h2]; ring

lemma coneSoftmax_continuous {m β : ℝ} (hm : 0 < m) :
    Continuous (fun p : ℝ × ℝ => coneSoftmax m β p.1 p.2) := by
  unfold coneSoftmax
  have h1 : Continuous (fun p : ℝ × ℝ => rexp (-(Real.sqrt 3 * p.1 - p.2) / Real.sqrt (2 * β))) :=
    continuous_rexp.comp ((((continuous_const.mul continuous_fst).sub continuous_snd).neg).div_const _)
  have h2 : Continuous (fun p : ℝ × ℝ => rexp (-(Real.sqrt 3 * p.1 + p.2) / Real.sqrt (2 * β))) :=
    continuous_rexp.comp ((((continuous_const.mul continuous_fst).add continuous_snd).neg).div_const _)
  refine ((continuous_const.add h1).add h2).inv₀ fun p => ne_of_gt ?_
  have hr1 := rexp_pos (-(Real.sqrt 3 * p.1 - p.2) / Real.sqrt (2 * β))
  have hr2 := rexp_pos (-(Real.sqrt 3 * p.1 + p.2) / Real.sqrt (2 * β))
  linarith

lemma rexp_neg_le_inv_of_pos {u : ℝ} (hu : 0 < u) : rexp (-u) ≤ u⁻¹ := by
  rw [rexp_neg]
  exact inv_anti₀ hu (by linarith [rexp_ge_one_add_of_nonneg hu.le])

lemma coneSoftmax_in_cone {m : ℝ} (hm : 0 < m) :
    ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≥ |y| + δ → |coneSoftmax m β x y - m⁻¹| ≤ ε := by
  intro δ hδ ε hε
  set β₁ : ℝ := (ε * m ^ 2 * δ / 2) ^ 2 / 2
  have hβ₁ : 0 < β₁ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hβ₁] with β hβ x y hxy
  have hβ_pos : 0 < β := hβ.1
  have hs2β : 0 < Real.sqrt (2 * β) := Real.sqrt_pos.mpr (by positivity)
  have h1 : δ ≤ Real.sqrt 3 * x - y := by linarith [le_abs_self y]
  have h2 : δ ≤ Real.sqrt 3 * x + y := by linarith [neg_le_abs y]
  have he1 : rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) ≤ Real.sqrt (2 * β) / δ := by
    have hle : -(Real.sqrt 3 * x - y) / Real.sqrt (2 * β) ≤ -(δ / Real.sqrt (2 * β)) := by
      rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right h1 hs2β.le)
    calc rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))
        ≤ rexp (-(δ / Real.sqrt (2 * β))) := rexp_mono hle
      _ ≤ (δ / Real.sqrt (2 * β))⁻¹ := rexp_neg_le_inv_of_pos (div_pos hδ hs2β)
      _ = Real.sqrt (2 * β) / δ := inv_div _ _
  have he2 : rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β)) ≤ Real.sqrt (2 * β) / δ := by
    have hle : -(Real.sqrt 3 * x + y) / Real.sqrt (2 * β) ≤ -(δ / Real.sqrt (2 * β)) := by
      rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_right h2 hs2β.le)
    calc rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
        ≤ rexp (-(δ / Real.sqrt (2 * β))) := rexp_mono hle
      _ ≤ (δ / Real.sqrt (2 * β))⁻¹ := rexp_neg_le_inv_of_pos (div_pos hδ hs2β)
      _ = Real.sqrt (2 * β) / δ := inv_div _ _
  set r₁ := rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))
  set r₂ := rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
  have hr1 : 0 < r₁ := rexp_pos _
  have hr2 : 0 < r₂ := rexp_pos _
  have hden_pos : 0 < m + r₁ + r₂ := by linarith
  have hdiff_nonpos : coneSoftmax m β x y - m⁻¹ ≤ 0 := sub_nonpos.mpr (coneSoftmax_le_inv hm x y)
  rw [abs_of_nonpos hdiff_nonpos]
  have heq : -(coneSoftmax m β x y - m⁻¹) = (r₁ + r₂) / (m * (m + r₁ + r₂)) := by
    unfold coneSoftmax
    rw [neg_sub, inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hm.ne' hden_pos.ne']
    ring
  rw [heq]
  have hsqrt_le : Real.sqrt (2 * β) ≤ ε * m ^ 2 * δ / 2 := by
    have hsq : 2 * β ≤ (ε * m ^ 2 * δ / 2) ^ 2 := by
      have : β < β₁ := hβ.2
      dsimp only [β₁] at this; linarith
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
  calc (r₁ + r₂) / (m * (m + r₁ + r₂))
      ≤ (2 * (Real.sqrt (2 * β) / δ)) / (m * m) :=
        div_le_div₀ (by positivity) (by linarith) (mul_pos hm hm) (mul_le_mul_of_nonneg_left (by linarith) hm.le)
    _ ≤ (2 * ((ε * m ^ 2 * δ / 2) / δ)) / (m * m) := by gcongr
    _ = ε := by field_simp [hm.ne', hδ.ne']

lemma coneSoftmax_out_cone {m : ℝ} (hm : 0 < m) :
    ∀ δ > 0, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ),
      ∀ x y : ℝ, Real.sqrt 3 * x ≤ |y| - δ → |coneSoftmax m β x y| ≤ ε := by
  intro δ hδ ε hε
  set β₁ : ℝ := (ε * δ) ^ 2 / 2
  have hβ₁ : 0 < β₁ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hβ₁] with β hβ x y hxy
  have hβ_pos : 0 < β := hβ.1
  have hs2β : 0 < Real.sqrt (2 * β) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_pos (coneSoftmax_pos hm x y)]
  have hden_ge : δ / Real.sqrt (2 * β) ≤
      m + rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) +
        rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β)) := by
    have hcase : δ ≤ -(Real.sqrt 3 * x - y) ∨ δ ≤ -(Real.sqrt 3 * x + y) := by
      by_cases hy : 0 ≤ y
      · left; rw [abs_of_nonneg hy] at hxy; linarith
      · right; rw [abs_of_neg (not_le.mp hy)] at hxy; linarith
    rcases hcase with hc | hc
    · have h1 : δ / Real.sqrt (2 * β) ≤ rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) := by
        have harg : δ / Real.sqrt (2 * β) ≤ -(Real.sqrt 3 * x - y) / Real.sqrt (2 * β) :=
          div_le_div_of_nonneg_right hc hs2β.le
        have := rexp_ge_one_add_of_nonneg (show 0 ≤ δ / Real.sqrt (2 * β) by positivity)
        linarith [rexp_mono harg]
      linarith [rexp_pos (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))]
    · have h2 : δ / Real.sqrt (2 * β) ≤ rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β)) := by
        have harg : δ / Real.sqrt (2 * β) ≤ -(Real.sqrt 3 * x + y) / Real.sqrt (2 * β) :=
          div_le_div_of_nonneg_right hc hs2β.le
        have := rexp_ge_one_add_of_nonneg (show 0 ≤ δ / Real.sqrt (2 * β) by positivity)
        linarith [rexp_mono harg]
      linarith [rexp_pos (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))]
  have hsqrt_le : Real.sqrt (2 * β) ≤ ε * δ := by
    have hsq : 2 * β ≤ (ε * δ) ^ 2 := by
      have : β < β₁ := hβ.2
      dsimp only [β₁] at this; linarith
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
  calc coneSoftmax m β x y
      ≤ (δ / Real.sqrt (2 * β))⁻¹ := inv_anti₀ (div_pos hδ hs2β) hden_ge
    _ = Real.sqrt (2 * β) / δ := inv_div _ _
    _ ≤ (ε * δ) / δ := by gcongr
    _ = ε := mul_div_cancel_right₀ ε hδ.ne'

lemma coneSoftmax_large_beta {m : ℝ} (hm : 1 ≤ m) :
    ∀ R > 0, ∀ ε > 0, ∀ᶠ β in atTop,
      ∀ x y : ℝ, |x| ≤ R → |y| ≤ R → |coneSoftmax m β x y - (m + 2)⁻¹| ≤ ε := by
  intro R hR ε hε
  set β₀ : ℝ := max ((3 * R) ^ 2 / 2) ((12 * R / ε) ^ 2 / 2) + 1
  filter_upwards [eventually_ge_atTop β₀] with β hβ x y hx hy
  have hβ_pos : 0 < β := lt_of_lt_of_le (by dsimp only [β₀]; positivity) hβ
  have hs2β : 0 < Real.sqrt (2 * β) := Real.sqrt_pos.mpr (by positivity)
  have h3R_le : 3 * R ≤ Real.sqrt (2 * β) := by
    have h1 : (3 * R) ^ 2 ≤ 2 * β := by
      have : (3 * R) ^ 2 / 2 ≤ β := ((le_max_left _ _).trans (by dsimp only [β₀]; linarith)).trans hβ
      linarith
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr h1
  have h12R_le : 12 * R / ε ≤ Real.sqrt (2 * β) := by
    have h1 : (12 * R / ε) ^ 2 ≤ 2 * β := by
      have : (12 * R / ε) ^ 2 / 2 ≤ β := ((le_max_right _ _).trans (by dsimp only [β₀]; linarith)).trans hβ
      linarith
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr h1
  have hs3_le2 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have harg_bd : ∀ a : ℝ, |a| ≤ 3 * R → |rexp (a / Real.sqrt (2 * β)) - 1| ≤ 6 * R / Real.sqrt (2 * β) := by
    intro a ha
    have ht_le : |a / Real.sqrt (2 * β)| ≤ 3 * R / Real.sqrt (2 * β) := by
      rw [abs_div, abs_of_pos hs2β]; exact div_le_div_of_nonneg_right ha hs2β.le
    have ht1 : |a / Real.sqrt (2 * β)| ≤ 1 := ht_le.trans ((div_le_one hs2β).mpr h3R_le)
    have htail := rexp_tail_bound ht1
    have hsq_le : (a / Real.sqrt (2 * β)) ^ 2 ≤ |a / Real.sqrt (2 * β)| := by
      rw [← sq_abs]; nlinarith [abs_nonneg (a / Real.sqrt (2 * β))]
    have htri := abs_add_le (rexp (a / Real.sqrt (2 * β)) - 1 - a / Real.sqrt (2 * β)) (a / Real.sqrt (2 * β))
    have hrew : (rexp (a / Real.sqrt (2 * β)) - 1 - a / Real.sqrt (2 * β)) + a / Real.sqrt (2 * β) =
        rexp (a / Real.sqrt (2 * β)) - 1 := by ring
    rw [hrew] at htri
    have h2mul : 2 * (3 * R / Real.sqrt (2 * β)) = 6 * R / Real.sqrt (2 * β) := by ring
    linarith
  have ha1 : |-(Real.sqrt 3 * x - y)| ≤ 3 * R := by
    rw [abs_neg]
    calc |Real.sqrt 3 * x - y| ≤ |Real.sqrt 3 * x| + |y| := abs_sub _ _
      _ = Real.sqrt 3 * |x| + |y| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 2 * R + R := by nlinarith [abs_nonneg x]
      _ = 3 * R := by ring
  have ha2 : |-(Real.sqrt 3 * x + y)| ≤ 3 * R := by
    rw [abs_neg]
    calc |Real.sqrt 3 * x + y| ≤ |Real.sqrt 3 * x| + |y| := abs_add_le _ _
      _ = Real.sqrt 3 * |x| + |y| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 2 * R + R := by nlinarith [abs_nonneg x]
      _ = 3 * R := by ring
  have hr1 := harg_bd _ ha1
  have hr2 := harg_bd _ ha2
  set D := m + rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) +
    rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
  have hD_ge1 : 1 ≤ D := by
    have he1 := rexp_pos (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β))
    have he2 := rexp_pos (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β))
    dsimp only [D]; linarith
  have hm2_ge1 : 1 ≤ m + 2 := by linarith
  have hD_diff : |D - (m + 2)| ≤ 12 * R / Real.sqrt (2 * β) := by
    have hrew : D - (m + 2) =
        (rexp (-(Real.sqrt 3 * x - y) / Real.sqrt (2 * β)) - 1) +
        (rexp (-(Real.sqrt 3 * x + y) / Real.sqrt (2 * β)) - 1) := by dsimp only [D]; ring
    rw [hrew]
    have h2mul : 6 * R / Real.sqrt (2 * β) + 6 * R / Real.sqrt (2 * β) = 12 * R / Real.sqrt (2 * β) := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hinv_eq : D⁻¹ - (m + 2)⁻¹ = -((D - (m + 2)) / (D * (m + 2))) := by
    rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
  change |D⁻¹ - (m + 2)⁻¹| ≤ ε
  rw [hinv_eq, abs_neg, abs_div, abs_of_pos (mul_pos (show 0 < D by linarith) (show 0 < m + 2 by linarith))]
  have hprod_ge1 : 1 ≤ D * (m + 2) := by nlinarith
  calc |D - (m + 2)| / (D * (m + 2)) ≤ |D - (m + 2)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hprod_ge1
    _ = |D - (m + 2)| := div_one _
    _ ≤ 12 * R / Real.sqrt (2 * β) := hD_diff
    _ ≤ 12 * R / (12 * R / ε) := div_le_div_of_nonneg_left (by positivity) (by positivity) h12R_le
    _ = ε := by field_simp [hR.ne', hε.ne']

private lemma continuous_of_prod_fin {q : ℕ} (i j : Fin q) {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) :
    Continuous (fun u : Fin q → ℝ => F (u i, u j)) := by
  have hpair : Continuous (fun u : Fin q → ℝ => (u i, u j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact hF.comp hpair

/-- Exact 2D polynomial expectations used for Markov tail bounds. -/
private lemma gaussExpect2_quad_tail (ε B R : ℝ) (_hR : 0 < R) :
    gaussExpect 2 (fun u => ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) = ε + 2 * B / R ^ 2 := by
  rw [gaussExpect2_eq_iter (fun x y => ε + B * (x ^ 2 + y ^ 2) / R ^ 2)]
  have hinner : ∀ x : ℝ, gaussExpect1D (fun y => ε + B * (x ^ 2 + y ^ 2) / R ^ 2) =
      (ε + B / R ^ 2) + (B / R ^ 2) * x ^ 2 := fun x => by
    have hrew : (fun y : ℝ => ε + B * (x ^ 2 + y ^ 2) / R ^ 2) =
        fun y => (ε + B * x ^ 2 / R ^ 2) + (B / R ^ 2) * y ^ 2 := funext fun y => by ring
    rw [hrew]
    have h1 : ImpIntegrable (fun y => (ε + B * x ^ 2 / R ^ 2) * gaussPdf y) :=
      impIntegrable_poly_gaussPdf continuous_const (C := |ε + B * x ^ 2 / R ^ 2|) (m := 0) (abs_nonneg _) fun y => by
        simp; linarith [abs_nonneg (ε + B * x ^ 2 / R ^ 2)]
    have h2 : ImpIntegrable (fun y => ((B / R ^ 2) * y ^ 2) * gaussPdf y) :=
      impIntegrable_poly_gaussPdf (continuous_const.mul (continuous_pow 2)) (C := |B / R ^ 2|) (m := 2) (abs_nonneg _) fun y => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg y), ← sq_abs y]; nlinarith [abs_nonneg (B / R ^ 2)]
    have h2' : ImpIntegrable (fun y => y ^ 2 * gaussPdf y) :=
      impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun y => by
        rw [abs_of_nonneg (sq_nonneg y), ← sq_abs y]; linarith
    rw [gaussExpect1D_add h1 h2, gaussExpect1D_const, gaussExpect1D_const_mul _ h2', gaussExpect1D_sq]
    ring
  rw [gaussExpect1D_congr hinner]
  have h1 : ImpIntegrable (fun x => (ε + B / R ^ 2) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf continuous_const (C := |ε + B / R ^ 2|) (m := 0) (abs_nonneg _) fun x => by
      simp; linarith [abs_nonneg (ε + B / R ^ 2)]
  have h2 : ImpIntegrable (fun x => ((B / R ^ 2) * x ^ 2) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_const.mul (continuous_pow 2)) (C := |B / R ^ 2|) (m := 2) (abs_nonneg _) fun x => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x), ← sq_abs x]; nlinarith [abs_nonneg (B / R ^ 2)]
  have h2' : ImpIntegrable (fun x => x ^ 2 * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun x => by
      rw [abs_of_nonneg (sq_nonneg x), ← sq_abs x]; linarith
  rw [gaussExpect1D_add h1 h2, gaussExpect1D_const, gaussExpect1D_const_mul _ h2', gaussExpect1D_sq]
  ring

private lemma gaussExpect2_quartic_tail_x (ε B R : ℝ) (_hR : 0 < R) :
    gaussExpect 2 (fun u => (ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) * ((u 0) ^ 2 + 1)) =
      2 * ε + 6 * B / R ^ 2 := by
  rw [gaussExpect2_eq_iter (fun x y => (ε + B * (x ^ 2 + y ^ 2) / R ^ 2) * (x ^ 2 + 1))]
  have hint_sq : ImpIntegrable (fun t => t ^ 2 * gaussPdf t) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun t => by
      rw [abs_of_nonneg (sq_nonneg t), ← sq_abs t]; linarith
  have hint_4 : ImpIntegrable (fun t => t ^ 4 * gaussPdf t) :=
    impIntegrable_poly_gaussPdf (continuous_pow 4) (C := 1) (m := 4) zero_le_one fun t => by
      have h4 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [abs_of_nonneg (by positivity), h4]; linarith
  have hinner : ∀ x : ℝ, gaussExpect1D (fun y => (ε + B * (x ^ 2 + y ^ 2) / R ^ 2) * (x ^ 2 + 1)) =
      (ε + B / R ^ 2) + (ε + 2 * B / R ^ 2) * x ^ 2 + (B / R ^ 2) * x ^ 4 := fun x => by
    have hrew : (fun y : ℝ => (ε + B * (x ^ 2 + y ^ 2) / R ^ 2) * (x ^ 2 + 1)) =
        fun y => (ε + B * x ^ 2 / R ^ 2) * (x ^ 2 + 1) + ((B / R ^ 2) * (x ^ 2 + 1)) * y ^ 2 := funext fun y => by ring
    rw [hrew]
    have h1 : ImpIntegrable (fun y => ((ε + B * x ^ 2 / R ^ 2) * (x ^ 2 + 1)) * gaussPdf y) :=
      impIntegrable_poly_gaussPdf continuous_const (C := |(ε + B * x ^ 2 / R ^ 2) * (x ^ 2 + 1)|) (m := 0) (abs_nonneg _) fun y => by
        simp; linarith [mul_nonneg (abs_nonneg (ε + B * x ^ 2 / R ^ 2)) (abs_nonneg (x ^ 2 + 1))]
    have h2 : ImpIntegrable (fun y => (((B / R ^ 2) * (x ^ 2 + 1)) * y ^ 2) * gaussPdf y) :=
      impIntegrable_poly_gaussPdf (continuous_const.mul (continuous_pow 2)) (C := |(B / R ^ 2) * (x ^ 2 + 1)|) (m := 2) (abs_nonneg _) fun y => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg y), ← sq_abs y]; nlinarith [abs_nonneg ((B / R ^ 2) * (x ^ 2 + 1))]
    rw [gaussExpect1D_add h1 h2, gaussExpect1D_const, gaussExpect1D_const_mul _ hint_sq, gaussExpect1D_sq]
    ring
  rw [gaussExpect1D_congr hinner]
  have h1 : ImpIntegrable (fun x => (ε + B / R ^ 2) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf continuous_const (C := |ε + B / R ^ 2|) (m := 0) (abs_nonneg _) fun x => by
      simp; linarith [abs_nonneg (ε + B / R ^ 2)]
  have h2 : ImpIntegrable (fun x => ((ε + 2 * B / R ^ 2) * x ^ 2) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_const.mul (continuous_pow 2)) (C := |ε + 2 * B / R ^ 2|) (m := 2) (abs_nonneg _) fun x => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x), ← sq_abs x]; nlinarith [abs_nonneg (ε + 2 * B / R ^ 2)]
  have h3 : ImpIntegrable (fun x => ((B / R ^ 2) * x ^ 4) * gaussPdf x) :=
    impIntegrable_poly_gaussPdf (continuous_const.mul (continuous_pow 4)) (C := |B / R ^ 2|) (m := 4) (abs_nonneg _) fun x => by
      have h4 : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      have hx4 : 0 ≤ x ^ 4 := by rw [← h4]; positivity
      rw [abs_mul, abs_of_nonneg hx4, h4]; nlinarith [abs_nonneg (B / R ^ 2)]
  obtain ⟨I1, hI1⟩ := h1
  obtain ⟨I2, hI2⟩ := h2
  have h12 : ImpIntegrable (fun x => ((ε + B / R ^ 2) + (ε + 2 * B / R ^ 2) * x ^ 2) * gaussPdf x) := by
    have : (fun x => ((ε + B / R ^ 2) + (ε + 2 * B / R ^ 2) * x ^ 2) * gaussPdf x) =
        fun x => (ε + B / R ^ 2) * gaussPdf x + ((ε + 2 * B / R ^ 2) * x ^ 2) * gaussPdf x := funext fun x => by ring
    rw [this]; exact ⟨I1 + I2, hasImpInt_add hI1 hI2⟩
  rw [gaussExpect1D_add h12 h3, gaussExpect1D_add ⟨I1, hI1⟩ ⟨I2, hI2⟩, gaussExpect1D_const,
    gaussExpect1D_const_mul _ hint_sq, gaussExpect1D_const_mul _ hint_4, gaussExpect1D_sq, gaussExpect1D_pow4]
  ring

/-- Polynomial Markov bounds for 2D Gaussian expectations of bounded functions small on `[-R, R]²`. -/
lemma gaussExpect2_bounds_of_compact {F : ℝ → ℝ → ℝ} (hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    {B ε R : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hR : 0 < R)
    (hglob : ∀ x y : ℝ, |F x y| ≤ B)
    (hcomp : ∀ x y : ℝ, |x| ≤ R → |y| ≤ R → |F x y| ≤ ε) :
    |gaussExpect 2 (fun u => F (u 0) (u 1))| ≤ ε + 2 * B / R ^ 2 ∧
    |gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 0) ^ 2 - 1))| ≤ 2 * ε + 6 * B / R ^ 2 ∧
    |gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 1) ^ 2 - 1))| ≤ 2 * ε + 6 * B / R ^ 2 := by
  have hpt : ∀ x y : ℝ, |F x y| ≤ ε + B * (x ^ 2 + y ^ 2) / R ^ 2 := fun x y => by
    by_cases hxy : |x| ≤ R ∧ |y| ≤ R
    · have h1 := hcomp x y hxy.1 hxy.2
      have h2 : 0 ≤ B * (x ^ 2 + y ^ 2) / R ^ 2 := by positivity
      linarith
    · have hgt : R ^ 2 ≤ x ^ 2 + y ^ 2 := by
        rw [not_and_or] at hxy
        rcases hxy with hx | hy
        · have hx' : R ≤ |x| := le_of_not_ge hx
          have := pow_le_pow_left₀ hR.le hx' 2
          rw [sq_abs] at this; linarith [sq_nonneg y]
        · have hy' : R ≤ |y| := le_of_not_ge hy
          have := pow_le_pow_left₀ hR.le hy' 2
          rw [sq_abs] at this; linarith [sq_nonneg x]
      have h1 : 1 ≤ (x ^ 2 + y ^ 2) / R ^ 2 := (one_le_div (sq_pos_of_pos hR)).mpr hgt
      have h2 : B ≤ B * ((x ^ 2 + y ^ 2) / R ^ 2) := by nlinarith
      calc |F x y| ≤ B := hglob x y
        _ ≤ B * ((x ^ 2 + y ^ 2) / R ^ 2) := h2
        _ = B * (x ^ 2 + y ^ 2) / R ^ 2 := by ring
        _ ≤ ε + B * (x ^ 2 + y ^ 2) / R ^ 2 := by linarith
  have hF_c2 : Continuous (fun u : Fin 2 → ℝ => F (u 0) (u 1)) :=
    continuous_of_prod_fin (0 : Fin 2) 1 hFc
  have hpgF : PolyGrowth 2 (fun u => F (u 0) (u 1)) :=
    polyGrowth_of_bounded (M := B) hF_c2 hB fun u => hglob (u 0) (u 1)
  have hpgU : PolyGrowth 2 (fun u => ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) := by
    have h0 : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2) := by
      simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)
    have h1 : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 1) ^ 2) := by
      simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q := 2) 1)
    have h2 := polyGrowth_add (polyGrowth_const (q := 2) ε) (polyGrowth_const_mul (B / R ^ 2) (polyGrowth_add h0 h1))
    convert h2 using 1; ext u; ring
  have hpg_x2_sub : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2 - 1) :=
    polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0))
      (polyGrowth_const 1)
  have hpg_x2_add : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2 + 1) :=
    polyGrowth_add (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0))
      (polyGrowth_const 1)
  have hpg_y2_sub : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 1) ^ 2 - 1) :=
    polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q := 2) 1))
      (polyGrowth_const 1)
  have hpg_y2_add : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 1) ^ 2 + 1) :=
    polyGrowth_add (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q := 2) 1))
      (polyGrowth_const 1)
  have habs_le_of_pg : ∀ {G U : (Fin 2 → ℝ) → ℝ}, PolyGrowth 2 G → PolyGrowth 2 U →
      (∀ u, |G u| ≤ U u) → |gaussExpect 2 G| ≤ gaussExpect 2 U := fun {G U} hG hU hbd => by
    have h1 := gaussExpect_mono hG hU fun u => (le_abs_self (G u)).trans (hbd u)
    have h2 := gaussExpect_mono (polyGrowth_const_mul (-1) hU) hG fun u => by
      have := (abs_le.mp (hbd u)).1; linarith
    rw [gaussExpect_const_mul (-1) hU] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  refine ⟨?_, ?_, ?_⟩
  · calc |gaussExpect 2 (fun u => F (u 0) (u 1))|
        ≤ gaussExpect 2 (fun u => ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) :=
          habs_le_of_pg hpgF hpgU fun u => hpt (u 0) (u 1)
      _ = ε + 2 * B / R ^ 2 := gaussExpect2_quad_tail ε B R hR
  · calc |gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 0) ^ 2 - 1))|
        ≤ gaussExpect 2 (fun u => (ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) * ((u 0) ^ 2 + 1)) :=
          habs_le_of_pg (polyGrowth_mul hpgF hpg_x2_sub) (polyGrowth_mul hpgU hpg_x2_add) fun u => by
            rw [abs_mul]
            have h1 : |(u 0) ^ 2 - 1| ≤ (u 0) ^ 2 + 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            exact mul_le_mul (hpt (u 0) (u 1)) h1 (abs_nonneg _) (by positivity)
      _ = 2 * ε + 6 * B / R ^ 2 := gaussExpect2_quartic_tail_x ε B R hR
  · have hswap : gaussExpect 2 (fun u => (ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) * ((u 1) ^ 2 + 1)) =
        gaussExpect 2 (fun u => (ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) * ((u 0) ^ 2 + 1)) := by
      have hs := gaussExpect_swap_zero_one (q := 0) (polyGrowth_mul hpgU hpg_y2_add)
      rw [← hs]; refine gaussExpect_congr fun u => ?_
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
    calc |gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 1) ^ 2 - 1))|
        ≤ gaussExpect 2 (fun u => (ε + B * ((u 0) ^ 2 + (u 1) ^ 2) / R ^ 2) * ((u 1) ^ 2 + 1)) :=
          habs_le_of_pg (polyGrowth_mul hpgF hpg_y2_sub) (polyGrowth_mul hpgU hpg_y2_add) fun u => by
            rw [abs_mul]
            have h1 : |(u 1) ^ 2 - 1| ≤ (u 1) ^ 2 + 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
            exact mul_le_mul (hpt (u 0) (u 1)) h1 (abs_nonneg _) (by positivity)
      _ = 2 * ε + 6 * B / R ^ 2 := by rw [hswap, gaussExpect2_quartic_tail_x ε B R hR]

/-- Exact orthogonal conjugation formula for `deltaMatrix` when `k = 1` and `p = 1`. -/
lemma deltaMatrix_conj_orth_one {C : ℕ} (M : Mode) (c : Fin 1 → Fin C) (α : Fin C)
    (G : Matrix (Fin (C + 1)) (Fin (C + 1)) ℝ) (β t c₀ : ℝ)
    (Q : Matrix (Fin (C + 1)) (Fin (C + 1)) ℝ) (hQ : Qᵀ * Q = 1)
    (hc₀ : c₀ < 1) (htW : ∀ g, t * fWeight M c α G β 0 g ≤ c₀) (a b : Fin (C + 1)) :
    (Qᵀ * deltaMatrix M (fun _ => 1) c α G β t * Q) a b =
      gaussExpect (C + 1) (fun u =>
        let fb := fWeight M c α G β 0 (Q *ᵥ u)
        let w := Qᵀ *ᵥ (fun i => psdSqrt G i (idxMu (0 : Fin 1)))
        (fb / (1 - t * fb)) *
          (u a * u b - (if a = b then (1 : ℝ) else 0) +
            Real.sqrt β * (u a * w b + w a * u b) + β * w a * w b)) := by
  let W := fWeight M c α G β 0
  have hWc : Continuous W := continuous_fWeight M c α G β 0
  have hW0 : ∀ g, 0 ≤ W g := fWeight_nonneg M c α G β 0
  have hW1 : ∀ g, W g ≤ 1 := fWeight_le_one M c α G β 0
  have h1c : 0 < 1 - c₀ := sub_pos.mpr hc₀
  have hpg_r : PolyGrowth (C + 1) (fun g => W g / (1 - t * W g)) := by
    have hc : Continuous (fun g => W g / (1 - t * W g)) :=
      hWc.div (continuous_const.sub (continuous_const.mul hWc)) fun g => ne_of_gt (by linarith [htW g])
    refine polyGrowth_of_bounded (M := (1 - c₀)⁻¹) hc (by positivity) fun g => ?_
    rw [abs_of_nonneg (div_nonneg (hW0 g) (by linarith [htW g])), ← one_div]
    exact div_le_div₀ zero_le_one (hW1 g) h1c (by linarith [htW g])
  let v : Fin (C + 1) → ℝ := fun i => psdSqrt G i (idxMu (0 : Fin 1))
  let term : Fin (C + 1) → Fin (C + 1) → (Fin (C + 1) → ℝ) → ℝ := fun i j g =>
    (W g / (1 - t * W g)) *
      (g i * g j - (if i = j then (1 : ℝ) else 0) +
        Real.sqrt β * (g i * v j + v i * g j) + β * v i * v j)
  have hpg_term : ∀ i j, PolyGrowth (C + 1) (term i j) := fun i j => by
    have hci := polyGrowth_coord (q := C + 1) i
    have hcj := polyGrowth_coord (q := C + 1) j
    have hq : PolyGrowth (C + 1) (fun g : Fin (C + 1) → ℝ =>
        g i * g j - (if i = j then (1 : ℝ) else 0) +
          Real.sqrt β * (g i * v j + v i * g j) + β * v i * v j) :=
      polyGrowth_add (polyGrowth_add (polyGrowth_sub (polyGrowth_mul hci hcj) (polyGrowth_const _))
        (polyGrowth_const_mul _ (polyGrowth_add (polyGrowth_mul hci (polyGrowth_const _))
          (polyGrowth_mul (polyGrowth_const _) hcj)))) (polyGrowth_const _)
    exact polyGrowth_mul hpg_r hq
  have hΔ : ∀ i j, deltaMatrix M (fun _ => 1) c α G β t i j = gaussExpect (C + 1) (term i j) := fun i j => by
    unfold deltaMatrix mixExpect
    simp only [Fin.sum_univ_one, one_mul]; rfl
  have hexp : (Qᵀ * deltaMatrix M (fun _ => 1) c α G β t * Q) a b =
      ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), (Q i a * Q j b) * gaussExpect (C + 1) (term i j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hΔ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  have hsum_in : ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), (Q i a * Q j b) * gaussExpect (C + 1) (term i j) =
      gaussExpect (C + 1) (fun g => ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), (Q i a * Q j b) * term i j g) := by
    rw [gaussExpect_sum Finset.univ _ (fun j _ => by
      have h1 : PolyGrowth (C + 1) (fun g => ∑ i : Fin (C + 1), (Q i a * Q j b) * term i j g) := by
        clear * - hpg_term
        induction (Finset.univ : Finset (Fin (C + 1))) using Finset.induction with
        | empty => simpa using polyGrowth_const (q := C + 1) 0
        | insert x s hx ih =>
          have : (fun g => ∑ i ∈ insert x s, (Q i a * Q j b) * term i j g) =
              fun g => (Q x a * Q j b) * term x j g + ∑ i ∈ s, (Q i a * Q j b) * term i j g :=
            funext fun g => Finset.sum_insert hx
          rw [this]; exact polyGrowth_add (polyGrowth_const_mul _ (hpg_term x j)) ih
      exact h1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gaussExpect_sum Finset.univ _ (fun i _ => polyGrowth_const_mul _ (hpg_term i j))]
    refine Finset.sum_congr rfl fun i _ => (gaussExpect_const_mul (Q i a * Q j b) (hpg_term i j)).symm
  rw [hsum_in]
  let w : Fin (C + 1) → ℝ := Qᵀ *ᵥ v
  have hcollapse : ∀ g : Fin (C + 1) → ℝ,
      ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), (Q i a * Q j b) * term i j g =
        (W g / (1 - t * W g)) *
          ((Qᵀ *ᵥ g) a * (Qᵀ *ᵥ g) b - (if a = b then (1 : ℝ) else 0) +
            Real.sqrt β * ((Qᵀ *ᵥ g) a * w b + w a * (Qᵀ *ᵥ g) b) + β * w a * w b) := fun g => by
    have hmul_out : ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), (Q i a * Q j b) * term i j g =
        (W g / (1 - t * W g)) * ∑ j : Fin (C + 1), ∑ i : Fin (C + 1),
          (Q i a * Q j b) * (g i * g j - (if i = j then (1 : ℝ) else 0) +
            Real.sqrt β * (g i * v j + v i * g j) + β * v i * v j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by dsimp only [term]; ring
    rw [hmul_out]; congr 1
    have hsplit : ∀ j i, (Q i a * Q j b) * (g i * g j - (if i = j then (1 : ℝ) else 0) +
          Real.sqrt β * (g i * v j + v i * g j) + β * v i * v j) =
        ((Q i a * g i) * (Q j b * g j) - (Q i a * Q j b) * (if i = j then (1 : ℝ) else 0)) +
        ((Real.sqrt β * ((Q i a * g i) * (Q j b * v j)) + Real.sqrt β * ((Q i a * v i) * (Q j b * g j))) +
          β * ((Q i a * v i) * (Q j b * v j))) := fun j i => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hQab : ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), Q i a * Q j b * (if i = j then (1 : ℝ) else 0) =
        if a = b then (1 : ℝ) else 0 := by
      have h1 : ∀ j, ∑ i : Fin (C + 1), Q i a * Q j b * (if i = j then (1 : ℝ) else 0) = Q j a * Q j b := fun j => by
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (fun h => absurd (Finset.mem_univ j) h)]
        simp
      simp_rw [h1]
      have h2 := congrFun (congrFun hQ a) b
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h2
    have hmul_sum_pair : ∀ (x y : Fin (C + 1) → ℝ),
        ∑ j : Fin (C + 1), ∑ i : Fin (C + 1), (Q i a * x i) * (Q j b * y j) =
          (Qᵀ *ᵥ x) a * (Qᵀ *ᵥ y) b := fun x y => by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      simp [Matrix.mulVec, dotProduct]
    rw [hmul_sum_pair g g, hQab, hmul_sum_pair g v, hmul_sum_pair v g, hmul_sum_pair v v]
    change _ = (Qᵀ *ᵥ g) a * (Qᵀ *ᵥ g) b - (if a = b then (1 : ℝ) else 0) +
      Real.sqrt β * ((Qᵀ *ᵥ g) a * (Qᵀ *ᵥ v) b + (Qᵀ *ᵥ v) a * (Qᵀ *ᵥ g) b) + β * (Qᵀ *ᵥ v) a * (Qᵀ *ᵥ v) b
    ring
  rw [gaussExpect_congr hcollapse]
  have hpg_col : PolyGrowth (C + 1) (fun g => (W g / (1 - t * W g)) *
      ((Qᵀ *ᵥ g) a * (Qᵀ *ᵥ g) b - (if a = b then (1 : ℝ) else 0) +
        Real.sqrt β * ((Qᵀ *ᵥ g) a * w b + w a * (Qᵀ *ᵥ g) b) + β * w a * w b)) := by
    have hlin : ∀ k : Fin (C + 1), PolyGrowth (C + 1) (fun g : Fin (C + 1) → ℝ => (Qᵀ *ᵥ g) k) := fun k => by
      have hrew : (fun g : Fin (C + 1) → ℝ => (Qᵀ *ᵥ g) k) = fun g => ∑ i : Fin (C + 1), Q i k * g i :=
        funext fun g => by simp [Matrix.mulVec, dotProduct]
      rw [hrew]
      clear * -
      induction (Finset.univ : Finset (Fin (C + 1))) using Finset.induction with
      | empty => simpa using polyGrowth_const (q := C + 1) 0
      | insert x s hx ih =>
        have : (fun g : Fin (C + 1) → ℝ => ∑ i ∈ insert x s, Q i k * g i) =
            fun g => Q x k * g x + ∑ i ∈ s, Q i k * g i := funext fun g => Finset.sum_insert hx
        rw [this]; exact polyGrowth_add (polyGrowth_const_mul _ (polyGrowth_coord x)) ih
    exact polyGrowth_mul hpg_r (polyGrowth_add (polyGrowth_add
      (polyGrowth_sub (polyGrowth_mul (hlin a) (hlin b)) (polyGrowth_const _))
      (polyGrowth_const_mul _ (polyGrowth_add (polyGrowth_mul (hlin a) (polyGrowth_const _))
        (polyGrowth_mul (polyGrowth_const _) (hlin b))))) (polyGrowth_const _))
  rw [← gaussExpect_orth hQ hpg_col]
  refine gaussExpect_congr fun u => ?_
  have hQu : Qᵀ *ᵥ (Q *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  rw [hQu]

end SharedConeTools

section CounterexampleA

/-- Mode-dependent weight profile `w_H(s) = s(1 - s)` and `w_I(s) = s^2` (when `c(0) ≠ α`). -/
def modeWeight (M : Mode) (s : ℝ) : ℝ :=
  match M with
  | Mode.H => s * (1 - s)
  | Mode.I => s ^ 2

lemma modeWeight_nonneg (M : Mode) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ modeWeight M s := by
  cases M <;> unfold modeWeight <;> nlinarith

lemma modeWeight_le_quarter (M : Mode) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 1 / 2) : modeWeight M s ≤ 1 / 4 := by
  cases M <;> unfold modeWeight <;> nlinarith [sq_nonneg (s - 1 / 2)]

lemma modeWeight_lipschitz (M : Mode) {s₁ s₂ : ℝ} (h10 : 0 ≤ s₁) (h11 : s₁ ≤ 1)
    (h20 : 0 ≤ s₂) (h21 : s₂ ≤ 1) : |modeWeight M s₁ - modeWeight M s₂| ≤ 2 * |s₁ - s₂| := by
  cases M <;> unfold modeWeight
  · have hrew : s₁ * (1 - s₁) - s₂ * (1 - s₂) = (1 - s₁ - s₂) * (s₁ - s₂) := by ring
    rw [hrew, abs_mul]
    have hbd : |1 - s₁ - s₂| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  · have hrew : s₁ ^ 2 - s₂ ^ 2 = (s₁ + s₂) * (s₁ - s₂) := by ring
    rw [hrew, abs_mul]
    have hbd : |s₁ + s₂| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

/-- Concrete Counterexample A data: `C = 4, k = 1, p = ![1], c = ![2], α = 0, φ = 25`. -/
def pA : Fin 1 → ℝ := fun _ => 1
def cA : Fin 1 → Fin 4 := fun _ => ⟨2, by decide⟩
def αA : Fin 4 := 0
def φA : ℝ := 25

def xA : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

def μA : Matrix (Fin 3) (Fin 1) ℝ := 0

def GA : Matrix (Fin (4 + 1)) (Fin (4 + 1)) ℝ :=
  (joinCols xA μA)ᵀ * joinCols xA μA

lemma pA_pos : ∀ b : Fin 1, 0 < pA b := fun _ => zero_lt_one
lemma pA_nonneg : ∀ b : Fin 1, 0 ≤ pA b := fun _ => zero_le_one
lemma pA_sum : ∑ b : Fin 1, pA b = 1 := by simp [pA]
lemma φA_pos : 0 < φA := by norm_num [φA]
lemma isFeasibleGram_GA : IsFeasibleGram GA := ⟨3, xA, μA, rfl⟩

/-- Explicit PSD square root of `topLeftBlock GA`. -/
noncomputable def R4A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
  ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0],
  ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0],
  ![0, 0, 1, 0],
  ![0, 0, 0, 1]
]

/-- Explicit PSD square root of `GA`. -/
noncomputable def R5A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
  ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0, 0],
  ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0, 0, 0],
  ![0, 0, 1, 0, 0],
  ![0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0]
]

lemma psdSqrt_topLeftBlock_GA : psdSqrt (topLeftBlock GA) = R4A := by
  have hGpsd : IsPsd GA := isPsd_of_isFeasibleGram isFeasibleGram_GA
  have hTL : IsPsd (topLeftBlock GA) := isPsd_submatrix hGpsd idxX
  have hR : IsPsd R4A := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [R4A]
    · have hq : v ⬝ᵥ (R4A *ᵥ v) = (1 / Real.sqrt 2) * (v 0 + v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, R4A]; ring
      rw [hq]; positivity
  rw [psdSqrt_eq_iff hTL hR]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R4A, topLeftBlock, GA, joinCols, xA, μA, idxX, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three] <;>
    (field_simp [hs2_ne]; linarith [hs2])

lemma psdSqrt_GA : psdSqrt GA = R5A := by
  have hGpsd : IsPsd GA := isPsd_of_isFeasibleGram isFeasibleGram_GA
  have hR : IsPsd R5A := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [R5A]
    · have hq : v ⬝ᵥ (R5A *ᵥ v) = (1 / Real.sqrt 2) * (v 0 + v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_five, R5A]; ring
      rw [hq]; positivity
  rw [psdSqrt_eq_iff hGpsd hR]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R5A, GA, joinCols, xA, μA, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three] <;>
    (field_simp [hs2_ne]; linarith [hs2])

lemma psdSqrt_GA_muCol (i : Fin 5) : psdSqrt GA i (idxMu (0 : Fin 1)) = 0 := by
  rw [psdSqrt_GA]; fin_cases i <;> simp [R5A, idxMu]

lemma muColX_GA (i : Fin 4) : muColX GA (0 : Fin 1) i = 0 := by
  fin_cases i <;> simp [muColX, GA, joinCols, xA, μA, idxX, idxMu, Matrix.mul_apply]

/-- Explicit 5×5 orthogonal change of coordinates for Counterexample A. -/
noncomputable def QA : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of ![
  ![1 / Real.sqrt 3, 0, 1 / Real.sqrt 6, 1 / Real.sqrt 2, 0],
  ![1 / Real.sqrt 3, 0, 1 / Real.sqrt 6, -(1 / Real.sqrt 2), 0],
  ![-(1 / Real.sqrt 6), 1 / Real.sqrt 2, 1 / Real.sqrt 3, 0, 0],
  ![-(1 / Real.sqrt 6), -(1 / Real.sqrt 2), 1 / Real.sqrt 3, 0, 0],
  ![0, 0, 0, 0, 1]
]

lemma QA_orth : QAᵀ * QA = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QA, Matrix.mul_apply, Fin.sum_univ_five] <;>
    (field_simp [h2ne, h3ne, h6ne]; nlinarith [hs2, hs3, hs6])

/-- Exact softmax reduction for Counterexample A under `g = QA *ᵥ u`. -/
lemma softmax_GA_QA {β : ℝ} (hβ : 0 < β) (u : Fin 5 → ℝ) :
    softmax αA (softmaxArg GA β 0 (QA *ᵥ u)) = coneSoftmax 2 β (u 0) (u 1) := by
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hβne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2β : Real.sqrt (2 * β) = Real.sqrt 2 * Real.sqrt β := Real.sqrt_mul (by norm_num) β
  set z0 := (2 / Real.sqrt 6) * u 0 + (1 / Real.sqrt 3) * u 2
  set z1 := -(1 / Real.sqrt 6) * u 0 + (1 / Real.sqrt 2) * u 1 + (1 / Real.sqrt 3) * u 2
  set z2 := -(1 / Real.sqrt 6) * u 0 - (1 / Real.sqrt 2) * u 1 + (1 / Real.sqrt 3) * u 2
  have harg : ∀ j : Fin 4, softmaxArg GA β 0 (QA *ᵥ u) j =
      (match j with | ⟨0, _⟩ => z0 | ⟨1, _⟩ => z0 | ⟨2, _⟩ => z1 | ⟨3, _⟩ => z2) / Real.sqrt β := by
    intro j
    unfold softmaxArg
    rw [muColX_GA, zero_add, psdSqrt_topLeftBlock_GA]
    congr 1
    fin_cases j <;>
      simp [R4A, headX, idxX, QA, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_five, z0, z1, z2, hs6_eq] <;>
      (field_simp [h2ne, h3ne]; ring_nf; try simp only [hs2]; try ring)
  unfold softmax αA
  rw [Fin.sum_univ_four, harg 0, harg 1, harg 2, harg 3]
  have hpos := rexp_pos (z0 / Real.sqrt β)
  have hdiff1 : z1 / Real.sqrt β - z0 / Real.sqrt β = -(Real.sqrt 3 * u 0 - u 1) / Real.sqrt (2 * β) := by
    dsimp only [z0, z1]; rw [hs6_eq, hs2β]; field_simp [h2ne, h3ne, hβne]; ring_nf; simp only [hs3]
  have hdiff2 : z2 / Real.sqrt β - z0 / Real.sqrt β = -(Real.sqrt 3 * u 0 + u 1) / Real.sqrt (2 * β) := by
    dsimp only [z0, z2]; rw [hs6_eq, hs2β]; field_simp [h2ne, h3ne, hβne]; ring_nf; simp only [hs3]
  unfold coneSoftmax
  rw [← hdiff1, ← hdiff2, rexp_sub, rexp_sub]
  have hden : 2 + rexp (z1 / Real.sqrt β) / rexp (z0 / Real.sqrt β) +
      rexp (z2 / Real.sqrt β) / rexp (z0 / Real.sqrt β) ≠ 0 := by
    have := rexp_pos (z1 / Real.sqrt β)
    have := rexp_pos (z2 / Real.sqrt β)
    positivity
  rw [inv_eq_one_div, div_eq_div_iff (by linarith [rexp_pos (z1 / Real.sqrt β), rexp_pos (z2 / Real.sqrt β)]) hden]
  field_simp [hpos.ne']; ring

lemma fWeight_GA_QA (M : Mode) {β : ℝ} (hβ : 0 < β) (u : Fin 5 → ℝ) :
    fWeight M cA αA GA β 0 (QA *ᵥ u) = modeWeight M (coneSoftmax 2 β (u 0) (u 1)) := by
  unfold fWeight
  rw [softmax_GA_QA hβ u]
  cases M
  · rfl
  · have hne : cA 0 ≠ αA := by decide
    simp [modeWeight, hne]

lemma fWeight_GA_le_quarter (M : Mode) {β : ℝ} (hβ : 0 < β) (g : Fin 5 → ℝ) :
    fWeight M cA αA GA β 0 g ≤ 1 / 4 := by
  have hQg : QA *ᵥ (QAᵀ *ᵥ g) = g := by
    have h1 : QA * QAᵀ = 1 := mul_eq_one_comm.mp QA_orth
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  rw [← hQg, fWeight_GA_QA M hβ]
  exact modeWeight_le_quarter M (coneSoftmax_pos (m := 2) (by norm_num) _ _).le
    (by simpa [one_div] using coneSoftmax_le_inv (m := 2) (by norm_num) ((QAᵀ *ᵥ g) 0) ((QAᵀ *ᵥ g) 1))

private lemma coneSoftmax2_pos (β x y : ℝ) : 0 < coneSoftmax 2 β x y :=
  coneSoftmax_pos (m := 2) (by norm_num) x y

private lemma coneSoftmax2_le_half (β x y : ℝ) : coneSoftmax 2 β x y ≤ 1 / 2 := by
  simpa [one_div] using coneSoftmax_le_inv (m := 2) (by norm_num) x y

private lemma modeWeight_cone2_nonneg (M : Mode) (β x y : ℝ) :
    0 ≤ modeWeight M (coneSoftmax 2 β x y) :=
  modeWeight_nonneg M (coneSoftmax2_pos β x y).le ((coneSoftmax2_le_half β x y).trans (by norm_num))

private lemma modeWeight_cone2_le_quarter (M : Mode) (β x y : ℝ) :
    modeWeight M (coneSoftmax 2 β x y) ≤ 1 / 4 :=
  modeWeight_le_quarter M (coneSoftmax2_pos β x y).le (coneSoftmax2_le_half β x y)

private lemma modeWeight_cone2_cont (M : Mode) (β : ℝ) :
    Continuous (fun p : ℝ × ℝ => modeWeight M (coneSoftmax 2 β p.1 p.2)) := by
  have hcs := coneSoftmax_continuous (m := 2) (β := β) (by norm_num)
  cases M <;> unfold modeWeight
  · exact hcs.mul (continuous_const.sub hcs)
  · exact hcs.pow 2

/-- 2D eigenvalue functions for Counterexample A after diagonalization by `QA`. -/
noncomputable def lam0A (M : Mode) (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := modeWeight M (coneSoftmax 2 β (u 0) (u 1))
    (w / (1 - t * w)) * ((u 0) ^ 2 - 1))

noncomputable def lam1A (M : Mode) (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := modeWeight M (coneSoftmax 2 β (u 0) (u 1))
    (w / (1 - t * w)) * ((u 1) ^ 2 - 1))

/-- Dropping the 3 trailing standard Gaussian coordinates of a 5D expectation depending only on `(u 0, u 1)`. -/
private lemma gaussExpect5_drop_tail (f : ℝ → ℝ → ℝ) :
    gaussExpect 5 (fun u => f (u 0) (u 1)) = gaussExpect 2 (fun u => f (u 0) (u 1)) := by
  simp only [gaussExpect, Fin.cons_zero, Fin.cons_one, gaussExpect1D_const]

/-- 5D expectation of `h(u 0, u 1) * (u a ^ 2 - 1)` vanishes for `a ∈ {2, 3, 4}`. -/
private lemma gaussExpect5_tail_sq_sub_one (f : ℝ → ℝ → ℝ) (a : Fin 5) (ha : 2 ≤ a.1) :
    gaussExpect 5 (fun u => f (u 0) (u 1) * ((u a) ^ 2 - 1)) = 0 := by
  have hint_sq : ImpIntegrable (fun t => t ^ 2 * gaussPdf t) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun t => by
      rw [abs_of_nonneg (sq_nonneg t), ← sq_abs]; linarith
  have hint_1 : ImpIntegrable (fun t => (1 : ℝ) * gaussPdf t) :=
    impIntegrable_poly_gaussPdf continuous_const (C := 1) (m := 0) zero_le_one fun t => by simp
  have h1d : ∀ c : ℝ, gaussExpect1D (fun t => c * (t ^ 2 - 1)) = 0 := fun c => by
    obtain ⟨I1, hI1⟩ := hint_sq
    obtain ⟨I2, hI2⟩ := hint_1
    have hsub : ImpIntegrable (fun t => (t ^ 2 - 1) * gaussPdf t) := by
      have : (fun t => (t ^ 2 - 1) * gaussPdf t) = fun t => t ^ 2 * gaussPdf t - (1 : ℝ) * gaussPdf t := funext fun t => by ring
      rw [this]; exact ⟨I1 - I2, hasImpInt_sub hI1 hI2⟩
    rw [gaussExpect1D_const_mul c hsub, gaussExpect1D_sub ⟨I1, hI1⟩ ⟨I2, hI2⟩, gaussExpect1D_sq, gaussExpect1D_const]
    ring
  have h2 : (⟨2, by decide⟩ : Fin 5) = Fin.succ (Fin.succ 0) := rfl
  have h3 : (⟨3, by decide⟩ : Fin 5) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
  have h4 : (⟨4, by decide⟩ : Fin 5) = Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))) := rfl
  fin_cases a
  · dsimp at ha; omega
  · dsimp at ha; omega
  · simp only [gaussExpect, h2, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, gaussExpect1D_const, h1d]
  · simp only [gaussExpect, h3, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, gaussExpect1D_const, h1d]
  · simp only [gaussExpect, h4, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, gaussExpect1D_const, h1d]

/-- Exact diagonalization of `deltaMatrix` for Counterexample A by `QA`. -/
lemma deltaMatrix_GA_diag (M : Mode) {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht4 : t < 4) :
    QAᵀ * deltaMatrix M pA cA αA GA β t * QA =
      Matrix.diagonal ![lam0A M β t, lam1A M β t, 0, 0, 0] := by
  have htW : ∀ g, t * fWeight M cA αA GA β 0 g ≤ t / 4 := fun g => by
    have := mul_le_mul_of_nonneg_left (fWeight_GA_le_quarter M hβ g) ht0; linarith
  have hc₀ : t / 4 < 1 := by linarith
  have h1c : 0 < 1 - t / 4 := by linarith
  let ρ : ℝ → ℝ → ℝ := fun x y =>
    let w := modeWeight M (coneSoftmax 2 β x y)
    w / (1 - t * w)
  have hρ_even : ∀ x y, ρ x (-y) = ρ x y := fun x y => by dsimp only [ρ]; rw [coneSoftmax_even]
  have hρ_cont : Continuous (fun p : ℝ × ℝ => ρ p.1 p.2) :=
    (modeWeight_cone2_cont M β).div (continuous_const.sub (continuous_const.mul (modeWeight_cone2_cont M β))) fun p =>
      ne_of_gt (by nlinarith [modeWeight_cone2_le_quarter M β p.1 p.2])
  have hρ_bd : ∀ x y, |ρ x y| ≤ (1 - t / 4)⁻¹ := fun x y => by
    have hw0 := modeWeight_cone2_nonneg M β x y
    have hw4 := modeWeight_cone2_le_quarter M β x y
    have hden : 1 - t / 4 ≤ 1 - t * modeWeight M (coneSoftmax 2 β x y) := by nlinarith
    dsimp only [ρ]; rw [abs_of_nonneg (div_nonneg hw0 (by linarith)), ← one_div]
    exact div_le_div₀ zero_le_one (by linarith) h1c hden
  ext a b
  change (QAᵀ * deltaMatrix M (fun _ => 1) cA αA GA β t * QA) a b = _
  rw [deltaMatrix_conj_orth_one M cA αA GA β t (t / 4) QA QA_orth hc₀ htW a b]
  have hw0 : QAᵀ *ᵥ (fun i => psdSqrt GA i (idxMu (0 : Fin 1))) = 0 := by
    ext i; simp [Matrix.mulVec, dotProduct, psdSqrt_GA_muCol]
  have hrew : ∀ u : Fin 5 → ℝ,
      (let fb := fWeight M cA αA GA β 0 (QA *ᵥ u)
       let w := QAᵀ *ᵥ (fun i => psdSqrt GA i (idxMu (0 : Fin 1)))
       (fb / (1 - t * fb)) * (u a * u b - (if a = b then (1 : ℝ) else 0) +
         Real.sqrt β * (u a * w b + w a * u b) + β * w a * w b)) =
      ρ (u 0) (u 1) * (u a * u b - (if a = b then (1 : ℝ) else 0)) := fun u => by
    dsimp only; rw [hw0, fWeight_GA_QA M hβ u]; simp [ρ]
  rw [gaussExpect_congr hrew]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, Matrix.diagonal_apply_eq]
    fin_cases a <;> dsimp only
    · change (gaussExpect 5 fun u => ρ (u 0) (u 1) * (u 0 * u 0 - 1)) = lam0A M β t
      rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 5 → ℝ, ρ (u 0) (u 1) * (u 0 * u 0 - 1) = ρ (u 0) (u 1) * ((u 0) ^ 2 - 1))]
      exact gaussExpect5_drop_tail (fun x y => ρ x y * (x ^ 2 - 1))
    · change (gaussExpect 5 fun u => ρ (u 0) (u 1) * (u 1 * u 1 - 1)) = lam1A M β t
      rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 5 → ℝ, ρ (u 0) (u 1) * (u 1 * u 1 - 1) = ρ (u 0) (u 1) * ((u 1) ^ 2 - 1))]
      exact gaussExpect5_drop_tail (fun x y => ρ x y * (y ^ 2 - 1))
    · rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 5 → ℝ, ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u ⟨2, by decide⟩ - 1) = ρ (u 0) (u 1) * ((u ⟨2, by decide⟩) ^ 2 - 1))]
      exact gaussExpect5_tail_sq_sub_one ρ ⟨2, by decide⟩ (by decide)
    · rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 5 → ℝ, ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u ⟨3, by decide⟩ - 1) = ρ (u 0) (u 1) * ((u ⟨3, by decide⟩) ^ 2 - 1))]
      exact gaussExpect5_tail_sq_sub_one ρ ⟨3, by decide⟩ (by decide)
    · rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 5 → ℝ, ρ (u 0) (u 1) * (u ⟨4, by decide⟩ * u ⟨4, by decide⟩ - 1) = ρ (u 0) (u 1) * ((u ⟨4, by decide⟩) ^ 2 - 1))]
      exact gaussExpect5_tail_sq_sub_one ρ ⟨4, by decide⟩ (by decide)
  · simp only [if_neg hab, sub_zero, Matrix.diagonal_apply_ne _ hab]
    -- Show E[ρ(u 0, u 1) * u a * u b] = 0 by flipping an odd coordinate k ∈ {a, b} with k ≠ 0
    have hρ_c5 : Continuous (fun u : Fin 5 → ℝ => ρ (u 0) (u 1)) :=
      continuous_of_prod_fin (0 : Fin 5) 1 hρ_cont
    have hpg : PolyGrowth 5 (fun u => ρ (u 0) (u 1) * (u a * u b)) :=
      polyGrowth_mul (polyGrowth_of_bounded (M := (1 - t / 4)⁻¹) hρ_c5 (by positivity) fun u => hρ_bd (u 0) (u 1))
        (polyGrowth_mul (polyGrowth_coord a) (polyGrowth_coord b))
    have hflip : ∃ k : Fin 5, (k = a ∨ k = b) ∧ k ≠ 0 := by
      by_cases ha0 : a = 0
      · exact ⟨b, Or.inr rfl, fun hb0 => hab (ha0.trans hb0.symm)⟩
      · exact ⟨a, Or.inl rfl, ha0⟩
    obtain ⟨k, hkab, hk0⟩ := hflip
    have hneg := gaussExpect_neg_coord k hpg
    have hodd : ∀ u : Fin 5 → ℝ,
        ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) *
          (Function.update u k (-u k) a * Function.update u k (-u k) b) =
        (-1 : ℝ) * (ρ (u 0) (u 1) * (u a * u b)) := fun u => by
      have h0 : Function.update u k (-u k) 0 = u 0 := Function.update_of_ne hk0.symm _ _
      have hρ_eq : ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) = ρ (u 0) (u 1) := by
        rw [h0]
        by_cases hk1 : k = 1
        · subst hk1; simp [hρ_even]
        · rw [Function.update_of_ne (Ne.symm hk1)]
      rw [hρ_eq]
      rcases hkab with rfl | rfl
      · rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]; ring
      · rw [Function.update_self, Function.update_of_ne hab]; ring
    rw [gaussExpect_congr hodd, gaussExpect_const_mul (-1) hpg] at hneg
    linarith

lemma det_counterexampleA (M : Mode) {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht4 : t < 4) :
    Matrix.det ((1 : Matrix (Fin 5) (Fin 5) ℝ) - (φA * t) • deltaMatrix M pA cA αA GA β t) =
      (1 - φA * t * lam0A M β t) * (1 - φA * t * lam1A M β t) := by
  rw [← det_conj_orth QA_orth]
  have hconj : QAᵀ * ((1 : Matrix (Fin 5) (Fin 5) ℝ) - (φA * t) • deltaMatrix M pA cA αA GA β t) * QA =
      Matrix.diagonal ![1 - φA * t * lam0A M β t, 1 - φA * t * lam1A M β t, 1, 1, 1] := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, QA_orth, Matrix.mul_smul, Matrix.smul_mul,
      deltaMatrix_GA_diag M hβ ht0 ht4]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hconj, Matrix.det_diagonal, Fin.prod_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact `bFunc` formula in 2D coordinates for Counterexample A. -/
lemma bFunc_GA_eq (M : Mode) {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht4 : t < 4) :
    bFunc pA (fWeight M cA αA GA β) φA t =
      φA * gaussExpect 2 (fun u =>
        let w := modeWeight M (coneSoftmax 2 β (u 0) (u 1))
        (t * w / (1 - t * w)) ^ 2) := by
  unfold bFunc mixExpect
  simp only [Fin.sum_univ_one, pA, one_mul]
  congr 1
  have htW : ∀ g, t * fWeight M cA αA GA β 0 g ≤ t / 4 := fun g => by
    have := mul_le_mul_of_nonneg_left (fWeight_GA_le_quarter M hβ g) ht0; linarith
  have hpg := polyGrowth_real_bTerm (continuous_fWeight M cA αA GA β) (fWeight_nonneg M cA αA GA β)
    (fWeight_le_one M cA αA GA β) ht0 (by linarith : t / 4 < 1) (fun b g => by fin_cases b; exact htW g) 0
  have hpg_sq : PolyGrowth 5 (fun g => (t * fWeight M cA αA GA β 0 g / (1 - t * fWeight M cA αA GA β 0 g)) ^ 2) := by
    have h1 := polyGrowth_mul hpg hpg
    convert h1 using 1; ext g; rw [sq]
  rw [← gaussExpect_orth QA_orth hpg_sq]
  have hrew : ∀ u : Fin 5 → ℝ,
      (t * fWeight M cA αA GA β 0 (QA *ᵥ u) / (1 - t * fWeight M cA αA GA β 0 (QA *ᵥ u))) ^ 2 =
      (t * modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
        (1 - t * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) ^ 2 := fun u => by
    rw [fWeight_GA_QA M hβ u]
  rw [gaussExpect_congr hrew]
  exact gaussExpect5_drop_tail (fun x y => (t * modeWeight M (coneSoftmax 2 β x y) /
    (1 - t * modeWeight M (coneSoftmax 2 β x y))) ^ 2)

/-- Small-`β` outlier existence for Counterexample A (both `Mode.H` and `Mode.I`). -/
lemma counterexampleA_small_beta_nonempty (M : Mode) :
    ∃ β₀ > 0, ∀ β : ℝ, (hβ : 0 < β) → β < β₀ →
      (effectiveRightOutliers M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ).Nonempty := by
  have hlip_r : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ 1 / 2 → 0 ≤ s₂ → s₂ ≤ 1 / 2 →
      |modeWeight M s₁ / (1 - modeWeight M s₁) - modeWeight M s₂ / (1 - modeWeight M s₂)| ≤ 4 * |s₁ - s₂| := by
    intro s₁ s₂ h10 h12 h20 h22
    have hw1 := modeWeight_le_quarter M h10 h12
    have hw2 := modeWeight_le_quarter M h20 h22
    have hd1 : 3 / 4 ≤ 1 - modeWeight M s₁ := by linarith
    have hd2 : 3 / 4 ≤ 1 - modeWeight M s₂ := by linarith
    have heq : modeWeight M s₁ / (1 - modeWeight M s₁) - modeWeight M s₂ / (1 - modeWeight M s₂) =
        (modeWeight M s₁ - modeWeight M s₂) / ((1 - modeWeight M s₁) * (1 - modeWeight M s₂)) := by
      rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
    rw [heq, abs_div, abs_of_pos (mul_pos (show 0 < 1 - modeWeight M s₁ by linarith) (show 0 < 1 - modeWeight M s₂ by linarith))]
    calc |modeWeight M s₁ - modeWeight M s₂| / ((1 - modeWeight M s₁) * (1 - modeWeight M s₂))
        ≤ (2 * |s₁ - s₂|) / ((3 / 4) * (3 / 4)) :=
          div_le_div₀ (by positivity) (modeWeight_lipschitz M h10 (by linarith) h20 (by linarith)) (by norm_num)
            (mul_le_mul hd1 hd2 (by norm_num) (by linarith))
      _ = (32 / 9) * |s₁ - s₂| := by ring
      _ ≤ 4 * |s₁ - s₂| := by linarith [abs_nonneg (s₁ - s₂)]
  have hw_half : modeWeight M (1 / 2) = 1 / 4 := by cases M <;> norm_num [modeWeight]
  have hw_zero : modeWeight M 0 = 0 := by cases M <;> norm_num [modeWeight]
  have hr_bd : ∀ β x y : ℝ,
      0 ≤ modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y)) ∧
      modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y)) ≤ 1 / 3 := fun β x y => by
    have hw0 := modeWeight_cone2_nonneg M β x y
    have hw4 := modeWeight_cone2_le_quarter M β x y
    refine ⟨div_nonneg hw0 (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]; linarith
  have hr_cont : ∀ β : ℝ, Continuous (fun p : ℝ × ℝ =>
      modeWeight M (coneSoftmax 2 β p.1 p.2) / (1 - modeWeight M (coneSoftmax 2 β p.1 p.2))) := fun β =>
    (modeWeight_cone2_cont M β).div (continuous_const.sub (modeWeight_cone2_cont M β)) fun p =>
      ne_of_gt (by linarith [modeWeight_cone2_le_quarter M β p.1 p.2])
  -- Limit 1: bFunc(1) → 25/27 < 1
  have hb_lim : Tendsto (fun β => gaussExpect 2 (fun u =>
      (modeWeight M (coneSoftmax 2 β (u 0) (u 1)) / (1 - modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 9 : ℝ) / 3)) := by
    refine gaussExpect2D_cone_const_limit
      (h := fun β x y => (modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y))) ^ 2)
      (M := 1 / 9) (c₀ := 1 / 9) (by norm_num) (fun β _ => (hr_cont β).pow 2)
      (fun β _ x y => by
        obtain ⟨hr0, hr1⟩ := hr_bd β x y
        rw [abs_of_nonneg (sq_nonneg _)]; nlinarith) ?_ ?_
    · intro δ hδ ε hε
      filter_upwards [coneSoftmax_in_cone (m := 2) (by norm_num) δ hδ (ε / 4) (by positivity)] with β hβ x y hxy
      have h1 := hlip_r (coneSoftmax 2 β x y) (1 / 2) (coneSoftmax2_pos β x y).le (coneSoftmax2_le_half β x y) (by norm_num) (by norm_num)
      have h2 := hβ x y hxy
      rw [hw_half] at h1
      set r := modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y))
      obtain ⟨hr0, hr1⟩ := hr_bd β x y
      have h1' : |r - 1 / 3| ≤ 4 * |coneSoftmax 2 β x y - 2⁻¹| := by
        dsimp only [r]; norm_num at h1 ⊢; exact h1
      have hrew : r ^ 2 - (1 / 9 : ℝ) = (r + 1 / 3) * (r - 1 / 3) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg (r - 1 / 3)]
    · intro δ hδ ε hε
      filter_upwards [coneSoftmax_out_cone (m := 2) (by norm_num) δ hδ (ε / 4) (by positivity)] with β hβ x y hxy
      have h1 := hlip_r (coneSoftmax 2 β x y) 0 (coneSoftmax2_pos β x y).le (coneSoftmax2_le_half β x y) le_rfl (by norm_num)
      have h2 := hβ x y hxy
      rw [hw_zero, zero_div, sub_zero, sub_zero] at h1
      set r := modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y))
      obtain ⟨hr0, hr1⟩ := hr_bd β x y
      rw [abs_of_nonneg (sq_nonneg r)]
      rw [abs_of_nonneg hr0] at h1
      nlinarith
  -- Limit 2: lam0A M β 1 → (1/3) * √3 / (2 Z_G²)
  have hlam_lim : Tendsto (fun β => lam0A M β 1) (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 3 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2))) := by
    have hlim := gaussExpect2D_cone_limit (h := fun β x y =>
        modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y)))
      (M := 1 / 3) (c₀ := 1 / 3) (by norm_num)
      (fun β _ => hr_cont β)
      (fun β _ x y => by obtain ⟨hr0, hr1⟩ := hr_bd β x y; rw [abs_of_nonneg hr0]; exact hr1)
      (fun δ hδ ε hε => by
        filter_upwards [coneSoftmax_in_cone (m := 2) (by norm_num) δ hδ (ε / 4) (by positivity)] with β hβ x y hxy
        have h1 := hlip_r (coneSoftmax 2 β x y) (1 / 2) (coneSoftmax2_pos β x y).le (coneSoftmax2_le_half β x y) (by norm_num) (by norm_num)
        rw [hw_half] at h1
        have h2 := hβ x y hxy
        have h1' : |modeWeight M (coneSoftmax 2 β x y) / (1 - modeWeight M (coneSoftmax 2 β x y)) - 1 / 3| ≤
            4 * |coneSoftmax 2 β x y - 2⁻¹| := by norm_num at h1 ⊢; exact h1
        linarith)
      (fun δ hδ ε hε => by
        filter_upwards [coneSoftmax_out_cone (m := 2) (by norm_num) δ hδ (ε / 4) (by positivity)] with β hβ x y hxy
        have h1 := hlip_r (coneSoftmax 2 β x y) 0 (coneSoftmax2_pos β x y).le (coneSoftmax2_le_half β x y) le_rfl (by norm_num)
        rw [hw_zero, zero_div, sub_zero, sub_zero] at h1
        linarith [hβ x y hxy])
    refine hlim.congr fun β => by unfold lam0A; exact gaussExpect_congr fun u => by simp
  -- Extract β₀ > 0 where bFunc(1) < 1 and 25 * lam0A M β 1 > 1
  have hb_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      φA * gaussExpect 2 (fun u =>
        (modeWeight M (coneSoftmax 2 β (u 0) (u 1)) / (1 - modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) ^ 2) < 1 := by
    have hlim' := hb_lim.const_mul φA
    have hlt : φA * ((1 / 9 : ℝ) / 3) < 1 := by norm_num [φA]
    exact hlim'.eventually (Iio_mem_nhds hlt)
  have hlam_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ), 1 < φA * lam0A M β 1 := by
    have hlim' := hlam_lim.const_mul φA
    have hgt : 1 < φA * ((1 / 3 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2)) := by
      have heq : φA * ((1 / 3 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2)) = 25 * Real.sqrt 3 / (6 * gaussZ ^ 2) := by
        dsimp only [φA]; ring
      rw [heq]; exact counterexampleA_ratio_gt_one
    exact hlim'.eventually (Ioi_mem_nhds hgt)
  have hboth := hb_ev.and hlam_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hboth
  obtain ⟨β₀, hβ₀, hβ₀_prop⟩ := hboth
  refine ⟨β₀, hβ₀, fun β hβ hβ_lt => ?_⟩
  have hmem : β ∈ Set.Ioi (0 : ℝ) := hβ
  have hdist : dist β 0 < β₀ := by rw [Real.dist_eq, sub_zero, abs_of_pos hβ]; exact hβ_lt
  obtain ⟨hB_lt1, hlam_gt1⟩ := hβ₀_prop hdist hmem
  have hB1 : bFunc pA (fWeight M cA αA GA β) φA 1 < 1 := by
    rw [bFunc_GA_eq M hβ zero_le_one (by norm_num)]
    simpa only [one_mul] using hB_lt1
  -- Continuity of g(t) := 1 - 25 * t * lam0A M β t on [0, 1] via direct Lipschitz bound
  let gFn : ℝ → ℝ := fun t => 1 - φA * t * lam0A M β t
  have hg_cont : ContinuousOn gFn (Set.Icc 0 1) := by
    have hlam_lip : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
        |lam0A M β t₁ - lam0A M β t₂| ≤ 2 * |t₁ - t₂| := by
      intro t₁ ht₁ t₂ ht₂
      let w : (Fin 2 → ℝ) → ℝ := fun u => modeWeight M (coneSoftmax 2 β (u 0) (u 1))
      have hw_c : Continuous w := continuous_of_prod_fin (0 : Fin 2) 1 (modeWeight_cone2_cont M β)
      have hw0 : ∀ u, 0 ≤ w u := fun u => modeWeight_cone2_nonneg M β (u 0) (u 1)
      have hw4 : ∀ u, w u ≤ 1 / 4 := fun u => modeWeight_cone2_le_quarter M β (u 0) (u 1)
      have hpg_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, PolyGrowth 2 (fun u => (w u / (1 - t * w u)) * ((u 0) ^ 2 - 1)) := fun t ht =>
        polyGrowth_mul (polyGrowth_of_bounded (M := 1 / 3)
          (hw_c.div (continuous_const.sub (continuous_const.mul hw_c)) fun u => ne_of_gt (by nlinarith [hw0 u, hw4 u, ht.1, ht.2]))
          (by norm_num) fun u => by
            rw [abs_of_nonneg (div_nonneg (hw0 u) (by nlinarith [hw0 u, hw4 u, ht.1, ht.2])), div_le_iff₀ (by nlinarith [hw0 u, hw4 u, ht.1, ht.2])]
            nlinarith [hw0 u, hw4 u, ht.1, ht.2])
          (polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1))
      unfold lam0A
      rw [← gaussExpect_sub (hpg_t t₁ ht₁) (hpg_t t₂ ht₂)]
      have hpg_bd : PolyGrowth 2 (fun u : Fin 2 → ℝ => |t₁ - t₂| * ((u 0) ^ 2 + 1)) :=
        polyGrowth_const_mul _ (polyGrowth_add (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1))
      have hpt_bd : ∀ u : Fin 2 → ℝ, |(w u / (1 - t₁ * w u)) * ((u 0) ^ 2 - 1) - (w u / (1 - t₂ * w u)) * ((u 0) ^ 2 - 1)| ≤
          |t₁ - t₂| * ((u 0) ^ 2 + 1) := fun u => by
        have hd1 : 3 / 4 ≤ 1 - t₁ * w u := by nlinarith [hw0 u, hw4 u, ht₁.1, ht₁.2]
        have hd2 : 3 / 4 ≤ 1 - t₂ * w u := by nlinarith [hw0 u, hw4 u, ht₂.1, ht₂.2]
        have heq : (w u / (1 - t₁ * w u)) * ((u 0) ^ 2 - 1) - (w u / (1 - t₂ * w u)) * ((u 0) ^ 2 - 1) =
            ((t₁ - t₂) * w u ^ 2 / ((1 - t₁ * w u) * (1 - t₂ * w u))) * ((u 0) ^ 2 - 1) := by
          rw [← sub_mul, div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
        rw [heq, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (w u)),
          abs_of_pos (mul_pos (show 0 < 1 - t₁ * w u by linarith) (show 0 < 1 - t₂ * w u by linarith))]
        have hfrac : |t₁ - t₂| * w u ^ 2 / ((1 - t₁ * w u) * (1 - t₂ * w u)) ≤ |t₁ - t₂| := by
          have hw2 : w u ^ 2 ≤ 1 / 16 := by nlinarith [hw0 u, hw4 u]
          calc |t₁ - t₂| * w u ^ 2 / ((1 - t₁ * w u) * (1 - t₂ * w u))
              ≤ (|t₁ - t₂| * (1 / 16)) / ((3 / 4) * (3 / 4)) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _)) (by norm_num)
                  (mul_le_mul hd1 hd2 (by norm_num) (by linarith))
            _ = (1 / 9) * |t₁ - t₂| := by ring
            _ ≤ |t₁ - t₂| := by linarith [abs_nonneg (t₁ - t₂)]
        have hx2 : |(u 0) ^ 2 - 1| ≤ (u 0) ^ 2 + 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        exact mul_le_mul hfrac hx2 (abs_nonneg _) (abs_nonneg _)
      have h1 := gaussExpect_mono (polyGrowth_sub (hpg_t t₁ ht₁) (hpg_t t₂ ht₂)) hpg_bd fun u => (le_abs_self _).trans (hpt_bd u)
      have h2 := gaussExpect_mono (polyGrowth_const_mul (-1) hpg_bd) (polyGrowth_sub (hpg_t t₁ ht₁) (hpg_t t₂ ht₂)) fun u => by
        have := (abs_le.mp (hpt_bd u)).1; linarith
      rw [gaussExpect_const_mul (-1) hpg_bd] at h2
      have hval : gaussExpect 2 (fun u : Fin 2 → ℝ => |t₁ - t₂| * ((u 0) ^ 2 + 1)) = 2 * |t₁ - t₂| := by
        rw [gaussExpect2_eq_iter (fun x _ => |t₁ - t₂| * (x ^ 2 + 1))]
        have h1d : ∀ x : ℝ, gaussExpect1D (fun _ => |t₁ - t₂| * (x ^ 2 + 1)) = |t₁ - t₂| * (x ^ 2 + 1) :=
          fun x => gaussExpect1D_const _
        rw [gaussExpect1D_congr h1d]
        have hsq : ImpIntegrable (fun x => x ^ 2 * gaussPdf x) :=
          impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun x => by
            rw [abs_of_nonneg (sq_nonneg x), ← sq_abs]; linarith
        have hone : ImpIntegrable (fun x => (1 : ℝ) * gaussPdf x) :=
          impIntegrable_poly_gaussPdf continuous_const (C := 1) (m := 0) zero_le_one fun x => by simp
        obtain ⟨I1, hI1⟩ := hsq
        obtain ⟨I2, hI2⟩ := hone
        have hadd : ImpIntegrable (fun x => (x ^ 2 + 1) * gaussPdf x) := by
          have : (fun x => (x ^ 2 + 1) * gaussPdf x) = fun x => x ^ 2 * gaussPdf x + (1 : ℝ) * gaussPdf x := funext fun x => by ring
          rw [this]; exact ⟨I1 + I2, hasImpInt_add hI1 hI2⟩
        rw [gaussExpect1D_const_mul _ hadd, gaussExpect1D_add ⟨I1, hI1⟩ ⟨I2, hI2⟩, gaussExpect1D_sq, gaussExpect1D_const]; ring
      rw [hval] at h1 h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hlam_cont : ContinuousOn (lam0A M β) (Set.Icc 0 1) := by
      intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
      refine ⟨ε / 3, by positivity, fun t ht hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      linarith [hlam_lip t ht t₀ ht₀]
    exact continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul hlam_cont)
  have hg0 : gFn 0 = 1 := by simp [gFn]
  have hg1 : gFn 1 < 0 := by dsimp only [gFn]; linarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc (gFn 1) (gFn 0) := ⟨hg1.le, by linarith [hg0]⟩
  obtain ⟨t_star, ht_mem, ht_eq⟩ := intermediate_value_Icc' zero_le_one hg_cont hmem0
  have ht_pos : 0 < t_star := lt_of_le_of_ne ht_mem.1 fun h0 => by rw [← h0, hg0] at ht_eq; norm_num at ht_eq
  have ht_lt1 : t_star < 1 := lt_of_le_of_ne ht_mem.2 fun h1 => by rw [h1] at ht_eq; linarith
  refine ⟨zZero pA (fWeight M cA αA GA β) φA β t_star, ?_⟩
  rw [zZero_mem_effectiveRightOutliers_iff M pA cA αA φA β t_star 1 (1 / 4) GA pA_nonneg pA_sum φA_pos hβ
    ht_pos ht_lt1 (by norm_num) (fun b g => by fin_cases b; simpa using fWeight_GA_le_quarter M hβ g) hB1]
  rw [det_counterexampleA M hβ ht_pos.le (by linarith)]
  have hfac : 1 - φA * t_star * lam0A M β t_star = 0 := ht_eq
  rw [hfac, zero_mul]

/-- Leaf 1 for large-`β` Counterexample A: `bFunc(3) > 1` for all sufficiently large `β`. -/
private lemma counterexampleA_large_beta_bFunc (M : Mode) :
    ∃ β_b > 0, ∀ β : ℝ, 0 < β → β_b ≤ β → 1 < bFunc pA (fWeight M cA αA GA β) φA 3 := by
  let c_inf : ℝ := modeWeight M (1 / 4)
  have hc_inf_0 : 0 ≤ c_inf := modeWeight_nonneg M (by norm_num) (by norm_num)
  have hc_inf_4 : c_inf ≤ 1 / 4 := modeWeight_le_quarter M (by norm_num) (by norm_num)
  have hlim_gt1 : 1 < φA * (3 * c_inf / (1 - 3 * c_inf)) ^ 2 := by
    cases M <;> dsimp only [c_inf, modeWeight, φA] <;> norm_num
  set gap : ℝ := φA * (3 * c_inf / (1 - 3 * c_inf)) ^ 2 - 1
  have hgap : 0 < gap := sub_pos.mpr hlim_gt1
  let B_b : ℝ := 18
  set R_b : ℝ := Real.sqrt (4 * φA * B_b / gap) + 1
  have hRb : 0 < R_b := by positivity
  have htail_b : φA * (2 * B_b / R_b ^ 2) < gap / 2 := by
    have hR2 : 4 * φA * B_b / gap < R_b ^ 2 := by
      have h1 : Real.sqrt (4 * φA * B_b / gap) < R_b := by dsimp only [R_b]; linarith
      have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity [φA_pos])] at h2
    rw [div_lt_iff₀ hgap] at hR2
    rw [mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hRb)]
    nlinarith [φA_pos]
  set ε_b : ℝ := gap / (4 * φA)
  have hεb : 0 < ε_b := by positivity [φA_pos]
  have hβ_b_ev : ∀ᶠ β in atTop, ∀ x y : ℝ, |x| ≤ R_b → |y| ≤ R_b →
      |coneSoftmax 2 β x y - (2 + 2 : ℝ)⁻¹| ≤ ε_b / 1000 :=
    coneSoftmax_large_beta (m := 2) (by norm_num) R_b hRb (ε_b / 1000) (by positivity)
  rw [Filter.eventually_atTop] at hβ_b_ev
  obtain ⟨β_b, hβ_b⟩ := hβ_b_ev
  refine ⟨max β_b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun β hβ hβ_ge => ?_⟩
  have hcs_b := hβ_b β ((le_max_left _ _).trans hβ_ge)
  rw [bFunc_GA_eq M hβ (by norm_num) (by norm_num)]
  let F : ℝ → ℝ → ℝ := fun x y =>
    (3 * modeWeight M (coneSoftmax 2 β x y) / (1 - 3 * modeWeight M (coneSoftmax 2 β x y))) ^ 2 -
    (3 * c_inf / (1 - 3 * c_inf)) ^ 2
  have hq3_cont : Continuous (fun p : ℝ × ℝ =>
      3 * modeWeight M (coneSoftmax 2 β p.1 p.2) / (1 - 3 * modeWeight M (coneSoftmax 2 β p.1 p.2))) :=
    (continuous_const.mul (modeWeight_cone2_cont M β)).div
      (continuous_const.sub (continuous_const.mul (modeWeight_cone2_cont M β))) fun p =>
        ne_of_gt (by linarith [modeWeight_cone2_le_quarter M β p.1 p.2])
  have hq3_sq_cont : Continuous (fun p : ℝ × ℝ =>
      (3 * modeWeight M (coneSoftmax 2 β p.1 p.2) / (1 - 3 * modeWeight M (coneSoftmax 2 β p.1 p.2))) ^ 2) :=
    hq3_cont.pow 2
  have hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hq3_sq_cont.sub continuous_const
  have hglob : ∀ x y, |F x y| ≤ B_b := fun x y => by
    have hw0 := modeWeight_cone2_nonneg M β x y
    have hw4 := modeWeight_cone2_le_quarter M β x y
    have h1 : 0 ≤ 3 * modeWeight M (coneSoftmax 2 β x y) / (1 - 3 * modeWeight M (coneSoftmax 2 β x y)) :=
      div_nonneg (by linarith) (by linarith)
    have h2 : 3 * modeWeight M (coneSoftmax 2 β x y) / (1 - 3 * modeWeight M (coneSoftmax 2 β x y)) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : 0 ≤ 3 * c_inf / (1 - 3 * c_inf) := div_nonneg (by linarith) (by linarith)
    have h4 : 3 * c_inf / (1 - 3 * c_inf) ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
    dsimp only [F, B_b]; rw [abs_le]; constructor <;> nlinarith
  have hcomp : ∀ x y, |x| ≤ R_b → |y| ≤ R_b → |F x y| ≤ ε_b := fun x y hx hy => by
    have hcs := hcs_b x y hx hy
    have h22 : (2 + 2 : ℝ)⁻¹ = 1 / 4 := by norm_num
    rw [h22] at hcs
    have hw_diff := modeWeight_lipschitz M (s₂ := 1 / 4) (coneSoftmax2_pos β x y).le
      ((coneSoftmax2_le_half β x y).trans (by norm_num)) (by norm_num) (by norm_num)
    have hw0 := modeWeight_cone2_nonneg M β x y
    have hw4 := modeWeight_cone2_le_quarter M β x y
    set a1 := 3 * modeWeight M (coneSoftmax 2 β x y) / (1 - 3 * modeWeight M (coneSoftmax 2 β x y))
    set a2 := 3 * c_inf / (1 - 3 * c_inf)
    have ha1_bd : 0 ≤ a1 ∧ a1 ≤ 3 := ⟨div_nonneg (by linarith) (by linarith), by dsimp only [a1]; rw [div_le_iff₀ (by linarith)]; linarith⟩
    have ha2_bd : 0 ≤ a2 ∧ a2 ≤ 3 := ⟨div_nonneg (by linarith) (by linarith), by dsimp only [a2]; rw [div_le_iff₀ (by linarith)]; linarith⟩
    have hdiff_a : |a1 - a2| ≤ 48 * |modeWeight M (coneSoftmax 2 β x y) - c_inf| := by
      have heq : a1 - a2 = 3 * (modeWeight M (coneSoftmax 2 β x y) - c_inf) /
          ((1 - 3 * modeWeight M (coneSoftmax 2 β x y)) * (1 - 3 * c_inf)) := by
        dsimp only [a1, a2]; rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
      rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (mul_pos (show 0 < 1 - 3 * modeWeight M (coneSoftmax 2 β x y) by linarith) (show 0 < 1 - 3 * c_inf by linarith))]
      calc 3 * |modeWeight M (coneSoftmax 2 β x y) - c_inf| /
              ((1 - 3 * modeWeight M (coneSoftmax 2 β x y)) * (1 - 3 * c_inf))
          ≤ 3 * |modeWeight M (coneSoftmax 2 β x y) - c_inf| / ((1 / 4) * (1 / 4)) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
        _ = 48 * |modeWeight M (coneSoftmax 2 β x y) - c_inf| := by ring
    dsimp only [F]; change |a1 ^ 2 - a2 ^ 2| ≤ ε_b
    rw [show a1 ^ 2 - a2 ^ 2 = (a1 + a2) * (a1 - a2) by ring, abs_mul, abs_of_nonneg (by linarith)]
    have h1 : |a1 - a2| ≤ 96 * (ε_b / 1000) := by linarith
    have h2 : (a1 + a2) * |a1 - a2| ≤ 6 * (96 * (ε_b / 1000)) :=
      mul_le_mul (by linarith) h1 (abs_nonneg _) (by norm_num)
    linarith
  have hbd := (gaussExpect2_bounds_of_compact hFc (by norm_num : (0 : ℝ) ≤ B_b) hεb.le hRb hglob hcomp).1
  have hpg_sq : PolyGrowth 2 (fun u => (3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
      (1 - 3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) ^ 2) :=
    polyGrowth_of_bounded (M := 9)
      (continuous_of_prod_fin (0 : Fin 2) 1 hq3_sq_cont)
      (by norm_num) fun u => by
        have hw0 := modeWeight_cone2_nonneg M β (u 0) (u 1)
        have hw4 := modeWeight_cone2_le_quarter M β (u 0) (u 1)
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : 0 ≤ 3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1)) / (1 - 3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1))) :=
          div_nonneg (by linarith) (by linarith)
        have h2 : 3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1)) / (1 - 3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1))) ≤ 3 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        nlinarith
  have hsub_eq : gaussExpect 2 (fun u => F (u 0) (u 1)) =
      gaussExpect 2 (fun u => (3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
        (1 - 3 * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) ^ 2) - (3 * c_inf / (1 - 3 * c_inf)) ^ 2 := by
    dsimp only [F]; rw [gaussExpect_sub hpg_sq (polyGrowth_const _), gaussExpect_const]
  rw [hsub_eq] at hbd
  have hlow := (abs_le.mp hbd).1
  have hmul := mul_le_mul_of_nonneg_left hlow φA_pos.le
  have hφ_ε : φA * ε_b = gap / 4 := by dsimp only [ε_b]; field_simp [φA_pos.ne']
  linarith [hgap]

/-- Leaf 2 for large-`β` Counterexample A: `|lam0A|, |lam1A| < 1/160` uniformly in `t ∈ [0, 3]`. -/
private lemma counterexampleA_large_beta_lam (M : Mode) :
    ∃ β_l > 0, ∀ β : ℝ, 0 < β → β_l ≤ β →
      ∀ t : ℝ, 0 ≤ t → t ≤ 3 → |lam0A M β t| < 1 / 160 ∧ |lam1A M β t| < 1 / 160 := by
  let c_inf : ℝ := modeWeight M (1 / 4)
  have hc_inf_0 : 0 ≤ c_inf := modeWeight_nonneg M (by norm_num) (by norm_num)
  have hc_inf_4 : c_inf ≤ 1 / 4 := modeWeight_le_quarter M (by norm_num) (by norm_num)
  let η_l : ℝ := 1 / 160
  let B_l : ℝ := 2
  set R_l : ℝ := Real.sqrt (24 * B_l / η_l) + 1
  have hRl : 0 < R_l := by positivity
  have htail_l : 6 * B_l / R_l ^ 2 < η_l / 4 := by
    have hR2 : 24 * B_l / η_l < R_l ^ 2 := by
      have h1 : Real.sqrt (24 * B_l / η_l) < R_l := by dsimp only [R_l]; linarith
      have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h2
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < η_l)] at hR2
    rw [div_lt_iff₀ (sq_pos_of_pos hRl)]
    dsimp only [B_l, η_l] at hR2 ⊢; linarith
  have hβ_l_ev : ∀ᶠ β in atTop, ∀ x y : ℝ, |x| ≤ R_l → |y| ≤ R_l →
      |coneSoftmax 2 β x y - (2 + 2 : ℝ)⁻¹| ≤ η_l / 256 :=
    coneSoftmax_large_beta (m := 2) (by norm_num) R_l hRl (η_l / 256) (by positivity)
  rw [Filter.eventually_atTop] at hβ_l_ev
  obtain ⟨β_l, hβ_l⟩ := hβ_l_ev
  refine ⟨max β_l 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun β _ hβ_ge t ht0 ht3 => ?_⟩
  have hcs_l := hβ_l β ((le_max_left _ _).trans hβ_ge)
  let c_t : ℝ := c_inf / (1 - t * c_inf)
  let F : ℝ → ℝ → ℝ := fun x y =>
    modeWeight M (coneSoftmax 2 β x y) / (1 - t * modeWeight M (coneSoftmax 2 β x y)) - c_t
  have htw_le : ∀ x y, t * modeWeight M (coneSoftmax 2 β x y) ≤ 3 / 4 := fun x y =>
    (mul_le_mul ht3 (modeWeight_cone2_le_quarter M β x y) (modeWeight_cone2_nonneg M β x y) (by norm_num)).trans (by norm_num)
  have htc_le : t * c_inf ≤ 3 / 4 :=
    (mul_le_mul ht3 hc_inf_4 hc_inf_0 (by norm_num)).trans (by norm_num)
  have hqt_cont : Continuous (fun p : ℝ × ℝ =>
      modeWeight M (coneSoftmax 2 β p.1 p.2) / (1 - t * modeWeight M (coneSoftmax 2 β p.1 p.2))) :=
    (modeWeight_cone2_cont M β).div (continuous_const.sub (continuous_const.mul (modeWeight_cone2_cont M β))) fun p =>
      ne_of_gt (by linarith [htw_le p.1 p.2])
  have hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hqt_cont.sub continuous_const
  have hglob : ∀ x y, |F x y| ≤ B_l := fun x y => by
    have hw0 := modeWeight_cone2_nonneg M β x y
    have hw4 := modeWeight_cone2_le_quarter M β x y
    have htw := htw_le x y
    have h1 : 0 ≤ modeWeight M (coneSoftmax 2 β x y) / (1 - t * modeWeight M (coneSoftmax 2 β x y)) :=
      div_nonneg hw0 (by linarith)
    have h2 : modeWeight M (coneSoftmax 2 β x y) / (1 - t * modeWeight M (coneSoftmax 2 β x y)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h3 : 0 ≤ c_t := div_nonneg hc_inf_0 (by linarith)
    have h4 : c_t ≤ 1 := by dsimp only [c_t]; rw [div_le_one (by linarith)]; linarith
    dsimp only [F, B_l]; rw [abs_le]; constructor <;> linarith
  have hcomp : ∀ x y, |x| ≤ R_l → |y| ≤ R_l → |F x y| ≤ η_l / 8 := fun x y hx hy => by
    have hcs := hcs_l x y hx hy
    have h22 : (2 + 2 : ℝ)⁻¹ = 1 / 4 := by norm_num
    rw [h22] at hcs
    have htw := htw_le x y
    have hw_diff := modeWeight_lipschitz M (s₂ := 1 / 4) (coneSoftmax2_pos β x y).le
      ((coneSoftmax2_le_half β x y).trans (by norm_num)) (by norm_num) (by norm_num)
    have hd1 : 1 / 4 ≤ 1 - t * modeWeight M (coneSoftmax 2 β x y) := by linarith
    have hd2 : 1 / 4 ≤ 1 - t * c_inf := by linarith
    have heq : F x y = (modeWeight M (coneSoftmax 2 β x y) - c_inf) /
        ((1 - t * modeWeight M (coneSoftmax 2 β x y)) * (1 - t * c_inf)) := by
      dsimp only [F, c_t]; rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
    rw [heq, abs_div, abs_of_pos (mul_pos (show 0 < 1 - t * modeWeight M (coneSoftmax 2 β x y) by linarith) (show 0 < 1 - t * c_inf by linarith))]
    calc |modeWeight M (coneSoftmax 2 β x y) - c_inf| /
            ((1 - t * modeWeight M (coneSoftmax 2 β x y)) * (1 - t * c_inf))
        ≤ |modeWeight M (coneSoftmax 2 β x y) - c_inf| / ((1 / 4) * (1 / 4)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (mul_le_mul hd1 hd2 (by norm_num) (by linarith))
      _ = 16 * |modeWeight M (coneSoftmax 2 β x y) - c_inf| := by ring
      _ ≤ 32 * |coneSoftmax 2 β x y - 1 / 4| := by linarith
      _ ≤ 32 * (η_l / 256) := by linarith
      _ = η_l / 8 := by ring
  have hbd := gaussExpect2_bounds_of_compact hFc (by norm_num : (0 : ℝ) ≤ B_l) (by positivity : (0 : ℝ) ≤ η_l / 8) hRl hglob hcomp
  have hpg_r : PolyGrowth 2 (fun u => modeWeight M (coneSoftmax 2 β (u 0) (u 1)) /
      (1 - t * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) :=
    polyGrowth_of_bounded (M := 1)
      (continuous_of_prod_fin (0 : Fin 2) 1 hqt_cont)
      zero_le_one fun u => by
        have hw0 := modeWeight_cone2_nonneg M β (u 0) (u 1)
        have hw4 := modeWeight_cone2_le_quarter M β (u 0) (u 1)
        have htw := htw_le (u 0) (u 1)
        rw [abs_of_nonneg (div_nonneg hw0 (by linarith)), div_le_one (by linarith)]; linarith
  have hzero_j : ∀ j : Fin 2, gaussExpect 2 (fun u => c_t * ((u j) ^ 2 - 1)) = 0 := fun j => by
    have hpg_j : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u j) ^ 2 - 1) :=
      polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) j) (polyGrowth_coord (q := 2) j))
        (polyGrowth_const 1)
    rw [gaussExpect_const_mul c_t hpg_j,
      gaussExpect_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) j) (polyGrowth_coord (q := 2) j))
        (polyGrowth_const 1),
      gaussExpect_coord_sq j, gaussExpect_const]; ring
  have heq0 : gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 0) ^ 2 - 1)) = lam0A M β t := by
    have hrew : ∀ u : Fin 2 → ℝ, F (u 0) (u 1) * ((u 0) ^ 2 - 1) =
        (modeWeight M (coneSoftmax 2 β (u 0) (u 1)) / (1 - t * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) * ((u 0) ^ 2 - 1) -
        c_t * ((u 0) ^ 2 - 1) := fun u => by dsimp only [F]; ring
    rw [gaussExpect_congr hrew, gaussExpect_sub
      (polyGrowth_mul hpg_r (polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1)))
      (polyGrowth_const_mul c_t (polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1))),
      hzero_j 0, sub_zero]; rfl
  have heq1 : gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 1) ^ 2 - 1)) = lam1A M β t := by
    have hrew : ∀ u : Fin 2 → ℝ, F (u 0) (u 1) * ((u 1) ^ 2 - 1) =
        (modeWeight M (coneSoftmax 2 β (u 0) (u 1)) / (1 - t * modeWeight M (coneSoftmax 2 β (u 0) (u 1)))) * ((u 1) ^ 2 - 1) -
        c_t * ((u 1) ^ 2 - 1) := fun u => by dsimp only [F]; ring
    rw [gaussExpect_congr hrew, gaussExpect_sub
      (polyGrowth_mul hpg_r (polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q := 2) 1)) (polyGrowth_const 1)))
      (polyGrowth_const_mul c_t (polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q := 2) 1)) (polyGrowth_const 1))),
      hzero_j 1, sub_zero]; rfl
  rw [heq0] at hbd
  rw [heq1] at hbd
  exact ⟨by linarith [hbd.2.1], by linarith [hbd.2.2]⟩

/-- Large-`β` outlier emptiness for Counterexample A (both `Mode.H` and `Mode.I`). -/
lemma counterexampleA_large_beta_empty (M : Mode) :
    ∃ β₂ > 0, ∀ β : ℝ, (hβ : 0 < β) → β₂ ≤ β →
      effectiveRightOutliers M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ = ∅ := by
  obtain ⟨β_b, hβ_b, hb_prop⟩ := counterexampleA_large_beta_bFunc M
  obtain ⟨β_l, hβ_l, hl_prop⟩ := counterexampleA_large_beta_lam M
  refine ⟨max β_b β_l, lt_of_lt_of_le hβ_b (le_max_left _ _), fun β hβ hβ_ge => ?_⟩
  have hB3 := hb_prop β hβ ((le_max_left _ _).trans hβ_ge)
  have hlam_small := hl_prop β hβ ((le_max_right _ _).trans hβ_ge)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx_mem
  have hx_gt : sSup (effectiveBulkLaw M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ).support < x := hx_mem.2.2
  have hbdd := (effectiveBulkLaw_support_bounded M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ).1
  set t := -(effectiveBulkLaw M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ).stieltjesReal x / (β * φA)
  have ht_pos : 0 < t := div_pos (neg_pos.mpr ((effectiveBulkLaw M pA cA αA φA β GA pA_nonneg pA_sum φA_pos hβ).stieltjesReal_neg hbdd hx_gt))
    (mul_pos hβ φA_pos)
  have ht_lt3 : t < 3 := effectiveBulkLaw_t_lt_of_bFunc_gt_one M pA cA αA φA β 3 (3 / 4) GA
    pA_nonneg pA_sum φA_pos hβ (by norm_num) (by norm_num)
    (fun b g => by fin_cases b; change 3 * fWeight M cA αA GA β 0 g ≤ 3 / 4; linarith [fWeight_GA_le_quarter M hβ g]) hB3 x hx_gt
  have hdet0 := (mem_effectiveRightOutliers_iff_det_delta M pA cA αA φA β x (3 / 4) GA
    pA_nonneg pA_sum φA_pos hβ hx_gt (by norm_num)
    (fun b g => by fin_cases b; change t * fWeight M cA αA GA β 0 g ≤ 3 / 4
                   exact (mul_le_mul ht_lt3.le (fWeight_GA_le_quarter M hβ g) (fWeight_nonneg M cA αA GA β 0 g) (by norm_num)).trans (by norm_num))).mp hx_mem
  rw [det_counterexampleA M hβ ht_pos.le (by linarith)] at hdet0
  obtain ⟨hl0, hl1⟩ := hlam_small t ht_pos.le ht_lt3.le
  have hfac0 : 0 < 1 - φA * t * lam0A M β t := by
    have : |φA * t * lam0A M β t| < 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos φA_pos, abs_of_pos ht_pos]
      have h1 : φA * t ≤ 75 := by dsimp only [φA]; linarith
      nlinarith [abs_nonneg (lam0A M β t)]
    linarith [(abs_lt.mp this).2]
  have hfac1 : 0 < 1 - φA * t * lam1A M β t := by
    have : |φA * t * lam1A M β t| < 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos φA_pos, abs_of_pos ht_pos]
      have h1 : φA * t ≤ 75 := by dsimp only [φA]; linarith
      nlinarith [abs_nonneg (lam1A M β t)]
    linarith [(abs_lt.mp this).2]
  nlinarith

/-- **Main Refutation Theorem (All Four Claims):**
There exists a single feasible problem instance `(C, k, p, c, α, φ, G)` with `C, k ≥ 1`,
`p_b > 0`, `∑ p_b = 1`, `φ > 0`, and `IsFeasibleGram G` that simultaneously refutes BOTH
the small-SNR no-outlier regime AND monotonicity of right-outlier existence in `β`, for BOTH
the Hessian mode `Mode.H` (`O_H`) and the Fisher/gradient-covariance mode `Mode.I` (`O_I`). -/
theorem disproof_all_four :
    ∃ (C k : ℕ) (p : Fin k → ℝ) (c : Fin k → Fin C) (α : Fin C) (φ : ℝ)
      (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
      (hp_pos : ∀ b, 0 < p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ),
      1 ≤ C ∧ 1 ≤ k ∧ IsFeasibleGram G ∧
      ∀ M : Mode,
        (∃ β₀ > 0, ∀ β (hβ : 0 < β), β < β₀ →
          (effectiveRightOutliers M p c α φ β G (fun b => (hp_pos b).le) hp_sum hφ hβ).Nonempty) ∧
        (¬ ∃ β₀ > 0, ∀ β (hβ : 0 < β), β < β₀ →
          effectiveRightOutliers M p c α φ β G (fun b => (hp_pos b).le) hp_sum hφ hβ = ∅) ∧
        (∃ β₁ β₂ : ℝ, ∃ (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂), β₁ < β₂ ∧
          (effectiveRightOutliers M p c α φ β₁ G (fun b => (hp_pos b).le) hp_sum hφ hβ₁).Nonempty ∧
          effectiveRightOutliers M p c α φ β₂ G (fun b => (hp_pos b).le) hp_sum hφ hβ₂ = ∅) := by
  refine ⟨4, 1, pA, cA, αA, φA, GA, pA_pos, pA_sum, φA_pos, by omega, by omega, isFeasibleGram_GA, fun M => ?_⟩
  obtain ⟨β₀, hβ₀, hsmall⟩ := counterexampleA_small_beta_nonempty M
  obtain ⟨β₂, hβ₂, hlarge⟩ := counterexampleA_large_beta_empty M
  refine ⟨⟨β₀, hβ₀, hsmall⟩, ?_, ?_⟩
  · rintro ⟨β₁, hβ₁, hempty⟩
    set β := min β₀ β₁ / 2
    have hβ_pos : 0 < β := by dsimp only [β]; positivity [lt_min hβ₀ hβ₁]
    have hne := hsmall β hβ_pos (by dsimp only [β]; linarith [min_le_left β₀ β₁])
    have he := hempty β hβ_pos (by dsimp only [β]; linarith [min_le_right β₀ β₁])
    rw [he] at hne; exact Set.not_nonempty_empty hne
  · set β₁ := min β₀ β₂ / 2
    have hβ₁ : 0 < β₁ := by dsimp only [β₁]; positivity [lt_min hβ₀ hβ₂]
    exact ⟨β₁, β₂, hβ₁, hβ₂, by dsimp only [β₁]; linarith [min_le_right β₀ β₂],
      hsmall β₁ hβ₁ (by dsimp only [β₁]; linarith [min_le_left β₀ β₂]),
      hlarge β₂ hβ₂ le_rfl⟩

end CounterexampleA

/-! ## Section 9: Non-Degenerate Strictly Positive-Definite Counterexample B (`disproof_O_I_posDef`) -/

section CounterexampleB_PosDef

/-- Concrete Counterexample B data: `C = 3, k = 1, p = ![1], c = ![1], α = 0, φ = 100`. -/
def pB : Fin 1 → ℝ := fun _ => 1
def cB : Fin 1 → Fin 3 := fun _ => ⟨1, by decide⟩
def αB : Fin 3 := 0
def φB : ℝ := 100

def xB : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]

def μB (ε : ℝ) : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of ![![0], ![0], ![0], ![ε]]

def GB (ε : ℝ) : Matrix (Fin (3 + 1)) (Fin (3 + 1)) ℝ :=
  Matrix.diagonal ![1, 1, 1, ε ^ 2]

lemma pB_pos : ∀ b : Fin 1, 0 < pB b := fun _ => zero_lt_one
lemma pB_nonneg : ∀ b : Fin 1, 0 ≤ pB b := fun _ => zero_le_one
lemma pB_sum : ∑ b : Fin 1, pB b = 1 := by simp [pB]
lemma φB_pos : 0 < φB := by norm_num [φB]

lemma GB_eq_gram (ε : ℝ) : GB ε = (joinCols xB (μB ε))ᵀ * joinCols xB (μB ε) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GB, joinCols, xB, μB, Matrix.mul_apply, Fin.sum_univ_four, sq]

lemma isFeasibleGram_GB (ε : ℝ) : IsFeasibleGram (GB ε) :=
  ⟨4, xB, μB ε, GB_eq_gram ε⟩

lemma μB_col_ne_zero {ε : ℝ} (hε : 0 < ε) (b : Fin 1) : (fun r : Fin 4 => μB ε r b) ≠ 0 := by
  fin_cases b
  intro h0
  have h3 := congrFun h0 ⟨3, by decide⟩
  simp [μB] at h3
  linarith

lemma isPosDefMat_GB {ε : ℝ} (hε : 0 < ε) : IsPosDefMat (GB ε) := by
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [GB]
  · have hq : v ⬝ᵥ (GB ε *ᵥ v) = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + ε ^ 2 * (v 3) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, GB]; ring
    rw [hq]
    have hex : ∃ i : Fin 4, v i ≠ 0 := by
      by_contra hall; push_neg at hall; exact hv (funext hall)
    obtain ⟨i, hi⟩ := hex
    have h0 : 0 ≤ (v 0) ^ 2 := sq_nonneg _
    have h1 : 0 ≤ (v 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (v 2) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ε ^ 2 * (v 3) ^ 2 := by positivity
    fin_cases i
    · have : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hi; linarith
    · have : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero hi; linarith
    · have : 0 < (v 2) ^ 2 := sq_pos_of_ne_zero hi; linarith
    · have : 0 < ε ^ 2 * (v 3) ^ 2 := mul_pos (sq_pos_of_pos hε) (sq_pos_of_ne_zero hi); linarith

lemma topLeftBlock_GB (ε : ℝ) : topLeftBlock (GB ε) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [topLeftBlock, GB, idxX]

lemma psdSqrt_topLeftBlock_GB (ε : ℝ) : psdSqrt (topLeftBlock (GB ε)) = 1 := by
  rw [topLeftBlock_GB]
  have h1psd : IsPsd (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    refine ⟨Matrix.isSymm_one, fun v => ?_⟩
    have : v ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      simp [dotProduct, Matrix.one_mulVec, Fin.sum_univ_three]; ring
    rw [this]; positivity
  rw [psdSqrt_eq_iff h1psd h1psd, Matrix.mul_one]

lemma psdSqrt_GB {ε : ℝ} (hε : 0 < ε) :
    psdSqrt (GB ε) = Matrix.diagonal ![1, 1, 1, ε] := by
  have hGpsd : IsPsd (GB ε) := isPsd_of_isFeasibleGram (isFeasibleGram_GB ε)
  have hRpsd : IsPsd (Matrix.diagonal (![1, 1, 1, ε] : Fin 4 → ℝ)) := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · have : v ⬝ᵥ (Matrix.diagonal (![1, 1, 1, ε] : Fin 4 → ℝ) *ᵥ v) =
          (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + ε * (v 3) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      rw [this]; positivity
  rw [psdSqrt_eq_iff hGpsd hRpsd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GB, Matrix.mul_apply, Fin.sum_univ_four, sq]

lemma muColX_GB (ε : ℝ) (i : Fin 3) : muColX (GB ε) (0 : Fin 1) i = 0 := by
  fin_cases i <;> simp [muColX, GB, idxX, idxMu]

/-- Explicit 4×4 orthogonal change of coordinates for Counterexample B. -/
noncomputable def QB : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![
  ![2 / Real.sqrt 6, 0, 1 / Real.sqrt 3, 0],
  ![-(1 / Real.sqrt 6), 1 / Real.sqrt 2, 1 / Real.sqrt 3, 0],
  ![-(1 / Real.sqrt 6), -(1 / Real.sqrt 2), 1 / Real.sqrt 3, 0],
  ![0, 0, 0, 1]
]

lemma QB_orth : QBᵀ * QB = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [QB, Matrix.mul_apply, Fin.sum_univ_four] <;>
    (field_simp [h2ne, h3ne, h6ne]; ring_nf; try simp only [hs2, hs3, hs6]; try ring)

lemma QB_mulVec_muCol {ε : ℝ} (hε : 0 < ε) :
    QBᵀ *ᵥ (fun i : Fin 4 => psdSqrt (GB ε) i (idxMu (0 : Fin 1))) = ![0, 0, 0, ε] := by
  ext i
  rw [psdSqrt_GB hε]
  fin_cases i <;> simp [QB, Matrix.mulVec, dotProduct, Fin.sum_univ_four, idxMu]

/-- Exact softmax reduction for Counterexample B under `g = QB *ᵥ u`. -/
lemma softmax_GB_QB (ε : ℝ) {β : ℝ} (hβ : 0 < β) (u : Fin 4 → ℝ) :
    softmax αB (softmaxArg (GB ε) β 0 (QB *ᵥ u)) = coneSoftmax 1 β (u 0) (u 1) := by
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hβne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2β : Real.sqrt (2 * β) = Real.sqrt 2 * Real.sqrt β := Real.sqrt_mul (by norm_num) β
  set z0 := (2 / Real.sqrt 6) * u 0 + (1 / Real.sqrt 3) * u 2
  set z1 := -(1 / Real.sqrt 6) * u 0 + (1 / Real.sqrt 2) * u 1 + (1 / Real.sqrt 3) * u 2
  set z2 := -(1 / Real.sqrt 6) * u 0 - (1 / Real.sqrt 2) * u 1 + (1 / Real.sqrt 3) * u 2
  have harg : ∀ j : Fin 3, softmaxArg (GB ε) β 0 (QB *ᵥ u) j =
      (match j with | ⟨0, _⟩ => z0 | ⟨1, _⟩ => z1 | ⟨2, _⟩ => z2) / Real.sqrt β := by
    intro j
    unfold softmaxArg
    rw [muColX_GB, zero_add, psdSqrt_topLeftBlock_GB, Matrix.one_mulVec]
    congr 1
    fin_cases j <;>
      simp [headX, idxX, QB, Matrix.mulVec, dotProduct, Fin.sum_univ_four, z0, z1, z2]
    ring
  unfold softmax αB
  rw [Fin.sum_univ_three, harg 0, harg 1, harg 2]
  have hpos := rexp_pos (z0 / Real.sqrt β)
  have hdiff1 : z1 / Real.sqrt β - z0 / Real.sqrt β = -(Real.sqrt 3 * u 0 - u 1) / Real.sqrt (2 * β) := by
    dsimp only [z0, z1]; rw [hs6_eq, hs2β]; field_simp [h2ne, h3ne, hβne]; ring_nf; simp only [hs3]
  have hdiff2 : z2 / Real.sqrt β - z0 / Real.sqrt β = -(Real.sqrt 3 * u 0 + u 1) / Real.sqrt (2 * β) := by
    dsimp only [z0, z2]; rw [hs6_eq, hs2β]; field_simp [h2ne, h3ne, hβne]; ring_nf; simp only [hs3]
  unfold coneSoftmax
  rw [← hdiff1, ← hdiff2, rexp_sub, rexp_sub]
  have hden : 1 + rexp (z1 / Real.sqrt β) / rexp (z0 / Real.sqrt β) +
      rexp (z2 / Real.sqrt β) / rexp (z0 / Real.sqrt β) ≠ 0 := by
    have := rexp_pos (z1 / Real.sqrt β)
    have := rexp_pos (z2 / Real.sqrt β)
    positivity
  rw [inv_eq_one_div, div_eq_div_iff (by linarith [rexp_pos (z1 / Real.sqrt β), rexp_pos (z2 / Real.sqrt β)]) hden]
  field_simp [hpos.ne']

lemma fWeight_GB_QB (ε : ℝ) {β : ℝ} (hβ : 0 < β) (u : Fin 4 → ℝ) :
    fWeight Mode.I cB αB (GB ε) β 0 (QB *ᵥ u) = (coneSoftmax 1 β (u 0) (u 1)) ^ 2 := by
  unfold fWeight
  rw [softmax_GB_QB ε hβ u]
  have hne : cB 0 ≠ αB := by decide
  simp [hne]

private lemma coneSoftmax1_pos (β x y : ℝ) : 0 < coneSoftmax 1 β x y :=
  coneSoftmax_pos (m := 1) zero_lt_one x y

private lemma coneSoftmax1_le_one (β x y : ℝ) : coneSoftmax 1 β x y ≤ 1 := by
  simpa using coneSoftmax_le_inv (m := 1) zero_lt_one x y

private lemma w1_cont (β : ℝ) : Continuous (fun p : ℝ × ℝ => (coneSoftmax 1 β p.1 p.2) ^ 2) :=
  (coneSoftmax_continuous (m := 1) (β := β) zero_lt_one).pow 2

private lemma w1_nonneg (β x y : ℝ) : 0 ≤ (coneSoftmax 1 β x y) ^ 2 := sq_nonneg _

private lemma w1_le_one (β x y : ℝ) : (coneSoftmax 1 β x y) ^ 2 ≤ 1 := by
  have h0 := (coneSoftmax1_pos β x y).le
  have h1 := coneSoftmax1_le_one β x y
  nlinarith

/-- 2D spectral kernel functions for Counterexample B (all independent of `ε`). -/
noncomputable def lam0B (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := (coneSoftmax 1 β (u 0) (u 1)) ^ 2
    (w / (1 - t * w)) * ((u 0) ^ 2 - 1))

noncomputable def lam1B (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := (coneSoftmax 1 β (u 0) (u 1)) ^ 2
    (w / (1 - t * w)) * ((u 1) ^ 2 - 1))

noncomputable def gam0B (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := (coneSoftmax 1 β (u 0) (u 1)) ^ 2
    (w / (1 - t * w)) * (u 0))

noncomputable def alp0B (β t : ℝ) : ℝ :=
  gaussExpect 2 (fun u =>
    let w := (coneSoftmax 1 β (u 0) (u 1)) ^ 2
    w / (1 - t * w))

private lemma gaussExpect4_drop_tail (f : ℝ → ℝ → ℝ) :
    gaussExpect 4 (fun u => f (u 0) (u 1)) = gaussExpect 2 (fun u => f (u 0) (u 1)) := by
  simp only [gaussExpect, Fin.cons_zero, Fin.cons_one, gaussExpect1D_const]

private lemma gaussExpect4_tail_sq_sub_one (f : ℝ → ℝ → ℝ) :
    gaussExpect 4 (fun u => f (u 0) (u 1) * ((u ⟨2, by decide⟩) ^ 2 - 1)) = 0 := by
  have hint_sq : ImpIntegrable (fun t => t ^ 2 * gaussPdf t) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun t => by
      rw [abs_of_nonneg (sq_nonneg t), ← sq_abs t]; linarith
  have hint_1 : ImpIntegrable (fun t => (1 : ℝ) * gaussPdf t) :=
    impIntegrable_poly_gaussPdf continuous_const (C := 1) (m := 0) zero_le_one fun t => by simp
  obtain ⟨I1, hI1⟩ := hint_sq
  obtain ⟨I2, hI2⟩ := hint_1
  have h1d : ∀ c : ℝ, gaussExpect1D (fun t => c * (t ^ 2 - 1)) = 0 := fun c => by
    have hsub : ImpIntegrable (fun t => (t ^ 2 - 1) * gaussPdf t) := by
      have : (fun t => (t ^ 2 - 1) * gaussPdf t) = fun t => t ^ 2 * gaussPdf t - (1 : ℝ) * gaussPdf t := funext fun t => by ring
      rw [this]; exact ⟨I1 - I2, hasImpInt_sub hI1 hI2⟩
    rw [gaussExpect1D_const_mul c hsub, gaussExpect1D_sub ⟨I1, hI1⟩ ⟨I2, hI2⟩, gaussExpect1D_sq, gaussExpect1D_const]; ring
  have h2 : (⟨2, by decide⟩ : Fin 4) = Fin.succ (Fin.succ 0) := rfl
  simp only [gaussExpect, h2, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, gaussExpect1D_const, h1d]

/-- Exact 4×4 block determinant identity for `[[a0, 0, 0, c], [0, a1, 0, 0], [0, 0, 1, 0], [c, 0, 0, a3]]`. -/
private lemma det_block4 (a0 a1 a3 c : ℝ) :
    Matrix.det (Matrix.of ![![a0, 0, 0, c], ![0, a1, 0, 0], ![0, 0, 1, 0], ![c, 0, 0, a3]] : Matrix (Fin 4) (Fin 4) ℝ) =
      a1 * (a0 * a3 - c ^ 2) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h1 : (Fin.succAbove (1 : Fin 4) 0) = 0 := by decide
  have h2 : (Fin.succAbove (1 : Fin 4) 1) = 2 := by decide
  have h3 : (Fin.succAbove (1 : Fin 4) 2) = 3 := by decide
  have h4 : (Fin.succAbove (2 : Fin 4) 0) = 0 := by decide
  have h5 : (Fin.succAbove (2 : Fin 4) 1) = 1 := by decide
  have h6 : (Fin.succAbove (2 : Fin 4) 2) = 3 := by decide
  have h7 : (Fin.succAbove (3 : Fin 4) 0) = 0 := by decide
  have h8 : (Fin.succAbove (3 : Fin 4) 1) = 1 := by decide
  have h9 : (Fin.succAbove (3 : Fin 4) 2) = 2 := by decide
  simp [Matrix.det_fin_three, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  ring

/-- Exact block-diagonalization of `deltaMatrix` for Counterexample B by `QB`. -/
lemma deltaMatrix_GB_conj {ε β t : ℝ} (hε : 0 < ε) (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    QBᵀ * deltaMatrix Mode.I pB cB αB (GB ε) β t * QB =
      Matrix.of ![
        ![lam0B β t, 0, 0, Real.sqrt β * ε * gam0B β t],
        ![0, lam1B β t, 0, 0],
        ![0, 0, 0, 0],
        ![Real.sqrt β * ε * gam0B β t, 0, 0, β * ε ^ 2 * alp0B β t]
      ] := by
  have htW : ∀ g, t * fWeight Mode.I cB αB (GB ε) β 0 g ≤ t := fun g => by
    have := mul_le_mul_of_nonneg_left (fWeight_le_one Mode.I cB αB (GB ε) β 0 g) ht0; linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let ρ : ℝ → ℝ → ℝ := fun x y =>
    let w := (coneSoftmax 1 β x y) ^ 2
    w / (1 - t * w)
  have hρ_even : ∀ x y, ρ x (-y) = ρ x y := fun x y => by dsimp only [ρ]; rw [coneSoftmax_even]
  have hρ_cont : Continuous (fun p : ℝ × ℝ => ρ p.1 p.2) :=
    (w1_cont β).div (continuous_const.sub (continuous_const.mul (w1_cont β))) fun p =>
      ne_of_gt (by have := mul_le_mul_of_nonneg_left (w1_le_one β p.1 p.2) ht0; linarith)
  have hρ_bd : ∀ x y, |ρ x y| ≤ (1 - t)⁻¹ := fun x y => by
    have hw0 := w1_nonneg β x y
    have hw1 := w1_le_one β x y
    have htw : t * (coneSoftmax 1 β x y) ^ 2 ≤ t := by
      have := mul_le_mul_of_nonneg_left hw1 ht0; linarith
    dsimp only [ρ]; rw [abs_of_nonneg (div_nonneg hw0 (by linarith)), ← one_div]
    exact div_le_div₀ zero_le_one hw1 h1t (by linarith)
  have hρ_c4 : Continuous (fun u : Fin 4 → ℝ => ρ (u 0) (u 1)) :=
    continuous_of_prod_fin (0 : Fin 4) 1 hρ_cont
  have hρ_pg4 : PolyGrowth 4 (fun u => ρ (u 0) (u 1)) :=
    polyGrowth_of_bounded (M := (1 - t)⁻¹) hρ_c4 (by positivity) fun u => hρ_bd (u 0) (u 1)
  have hint_id : ImpIntegrable (fun s => s * gaussPdf s) :=
    impIntegrable_poly_gaussPdf continuous_id (C := 1) (m := 1) zero_le_one fun s => by simp
  have hint_sq : ImpIntegrable (fun s => s ^ 2 * gaussPdf s) :=
    impIntegrable_poly_gaussPdf (continuous_pow 2) (C := 1) (m := 2) zero_le_one fun s => by
      rw [abs_of_nonneg (sq_nonneg s), ← sq_abs s]; linarith
  have hint_1 : ImpIntegrable (fun s => (1 : ℝ) * gaussPdf s) :=
    impIntegrable_poly_gaussPdf continuous_const (C := 1) (m := 0) zero_le_one fun s => by simp
  have hquad1d : ∀ a b c : ℝ, gaussExpect1D (fun s => a * (s ^ 2 - 1) + b * s + c) = c := fun a b c => by
    obtain ⟨I1, hI1⟩ := hint_sq
    obtain ⟨I2, hI2⟩ := hint_id
    obtain ⟨I3, hI3⟩ := hint_1
    have ha : ImpIntegrable (fun s => (a * (s ^ 2 - 1)) * gaussPdf s) := by
      have : (fun s => (a * (s ^ 2 - 1)) * gaussPdf s) = fun s => a * (s ^ 2 * gaussPdf s - (1 : ℝ) * gaussPdf s) := funext fun s => by ring
      rw [this]; exact ⟨a * (I1 - I3), hasImpInt_const_mul a (hasImpInt_sub hI1 hI3)⟩
    have hb : ImpIntegrable (fun s => (b * s) * gaussPdf s) := by
      have : (fun s => (b * s) * gaussPdf s) = fun s => b * (s * gaussPdf s) := funext fun s => by ring
      rw [this]; exact ⟨b * I2, hasImpInt_const_mul b hI2⟩
    have hc : ImpIntegrable (fun s => c * gaussPdf s) := by
      have : (fun s => c * gaussPdf s) = fun s => c * ((1 : ℝ) * gaussPdf s) := funext fun s => by ring
      rw [this]; exact ⟨c * I3, hasImpInt_const_mul c hI3⟩
    obtain ⟨Ia, hIa⟩ := ha
    obtain ⟨Ib, hIb⟩ := hb
    have hab : ImpIntegrable (fun s => (a * (s ^ 2 - 1) + b * s) * gaussPdf s) := by
      have : (fun s => (a * (s ^ 2 - 1) + b * s) * gaussPdf s) =
          fun s => (a * (s ^ 2 - 1)) * gaussPdf s + (b * s) * gaussPdf s := funext fun s => by ring
      rw [this]; exact ⟨Ia + Ib, hasImpInt_add hIa hIb⟩
    have hsub_int : ImpIntegrable (fun s => (s ^ 2 - 1) * gaussPdf s) := by
      have : (fun s => (s ^ 2 - 1) * gaussPdf s) = fun s => s ^ 2 * gaussPdf s - (1 : ℝ) * gaussPdf s := funext fun s => by ring
      rw [this]; exact ⟨I1 - I3, hasImpInt_sub hI1 hI3⟩
    rw [gaussExpect1D_add hab hc, gaussExpect1D_add ⟨Ia, hIa⟩ ⟨Ib, hIb⟩,
      gaussExpect1D_const_mul a hsub_int, gaussExpect1D_sub ⟨I1, hI1⟩ ⟨I3, hI3⟩,
      gaussExpect1D_sq, gaussExpect1D_const, gaussExpect1D_const_mul b ⟨I2, hI2⟩, gaussExpect1D_id,
      gaussExpect1D_const]
    ring
  -- Helper: oddness kills E[ρ(u 0, u 1) * u a * u b] whenever a ≠ b
  have hoff_zero : ∀ a b : Fin 4, a ≠ b → gaussExpect 4 (fun u => ρ (u 0) (u 1) * (u a * u b)) = 0 := fun a b hab => by
    have hpg : PolyGrowth 4 (fun u => ρ (u 0) (u 1) * (u a * u b)) :=
      polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord a) (polyGrowth_coord b))
    have hflip : ∃ k : Fin 4, (k = a ∨ k = b) ∧ k ≠ 0 := by
      by_cases ha0 : a = 0
      · exact ⟨b, Or.inr rfl, fun hb0 => hab (ha0.trans hb0.symm)⟩
      · exact ⟨a, Or.inl rfl, ha0⟩
    obtain ⟨k, hkab, hk0⟩ := hflip
    have hneg := gaussExpect_neg_coord k hpg
    have hodd : ∀ u : Fin 4 → ℝ,
        ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) *
          (Function.update u k (-u k) a * Function.update u k (-u k) b) =
        (-1 : ℝ) * (ρ (u 0) (u 1) * (u a * u b)) := fun u => by
      have h0 : Function.update u k (-u k) 0 = u 0 := Function.update_of_ne hk0.symm _ _
      have hρ_eq : ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) = ρ (u 0) (u 1) := by
        rw [h0]
        by_cases hk1 : k = 1
        · subst hk1; simp [hρ_even]
        · rw [Function.update_of_ne (Ne.symm hk1)]
      rw [hρ_eq]
      rcases hkab with rfl | rfl
      · rw [Function.update_self, Function.update_of_ne (Ne.symm hab)]; ring
      · rw [Function.update_self, Function.update_of_ne hab]; ring
    rw [gaussExpect_congr hodd, gaussExpect_const_mul (-1) hpg] at hneg
    linarith
  -- Helper: E[ρ(u 0, u 1) * u k] = 0 for k ∈ {1, 2}
  have hodd_single : ∀ k : Fin 4, k ≠ 0 → gaussExpect 4 (fun u => ρ (u 0) (u 1) * u k) = 0 := fun k hk0 => by
    have hpg : PolyGrowth 4 (fun u => ρ (u 0) (u 1) * u k) := polyGrowth_mul hρ_pg4 (polyGrowth_coord k)
    have hneg := gaussExpect_neg_coord k hpg
    have hodd : ∀ u : Fin 4 → ℝ,
        ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) * Function.update u k (-u k) k =
        (-1 : ℝ) * (ρ (u 0) (u 1) * u k) := fun u => by
      have h0 : Function.update u k (-u k) 0 = u 0 := Function.update_of_ne hk0.symm _ _
      have hρ_eq : ρ (Function.update u k (-u k) 0) (Function.update u k (-u k) 1) = ρ (u 0) (u 1) := by
        rw [h0]
        by_cases hk1 : k = 1
        · subst hk1; simp [hρ_even]
        · rw [Function.update_of_ne (Ne.symm hk1)]
      rw [hρ_eq, Function.update_self]; ring
    rw [gaussExpect_congr hodd, gaussExpect_const_mul (-1) hpg] at hneg
    linarith
  ext a b
  change (QBᵀ * deltaMatrix Mode.I (fun _ => 1) cB αB (GB ε) β t * QB) a b = _
  rw [deltaMatrix_conj_orth_one Mode.I cB αB (GB ε) β t t QB QB_orth ht1 htW a b]
  have hrew : ∀ u : Fin 4 → ℝ,
      (let fb := fWeight Mode.I cB αB (GB ε) β 0 (QB *ᵥ u)
       let w := QBᵀ *ᵥ (fun i => psdSqrt (GB ε) i (idxMu (0 : Fin 1)))
       (fb / (1 - t * fb)) * (u a * u b - (if a = b then (1 : ℝ) else 0) +
         Real.sqrt β * (u a * w b + w a * u b) + β * w a * w b)) =
      ρ (u 0) (u 1) * (u a * u b - (if a = b then (1 : ℝ) else 0) +
        Real.sqrt β * (u a * (![0, 0, 0, ε] : Fin 4 → ℝ) b + (![0, 0, 0, ε] : Fin 4 → ℝ) a * u b) +
        β * (![0, 0, 0, ε] : Fin 4 → ℝ) a * (![0, 0, 0, ε] : Fin 4 → ℝ) b) := fun u => by
    dsimp only; rw [QB_mulVec_muCol hε, fWeight_GB_QB ε hβ u]
  rw [gaussExpect_congr hrew]
  fin_cases a <;> fin_cases b <;> dsimp only
  · -- (0, 0)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u 0 * u 0 - 1 + Real.sqrt β * (u 0 * 0 + 0 * u 0) + β * 0 * 0)) = lam0B β t
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u 0 * u 0 - 1 + Real.sqrt β * (u 0 * 0 + 0 * u 0) + β * 0 * 0) = ρ (u 0) (u 1) * ((u 0) ^ 2 - 1))]
    exact gaussExpect4_drop_tail (fun x y => ρ x y * (x ^ 2 - 1))
  · -- (0, 1)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u 0 * u 1 - 0 + Real.sqrt β * (u 0 * 0 + 0 * u 1) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u 0 * u 1 - 0 + Real.sqrt β * (u 0 * 0 + 0 * u 1) + β * 0 * 0) = ρ (u 0) (u 1) * (u 0 * u 1))]
    exact hoff_zero 0 1 (by decide)
  · -- (0, 2)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u 0 * u ⟨2, by decide⟩ - 0 + Real.sqrt β * (u 0 * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u 0 * u ⟨2, by decide⟩ - 0 + Real.sqrt β * (u 0 * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0) =
      ρ (u 0) (u 1) * (u 0 * u ⟨2, by decide⟩))]
    exact hoff_zero 0 ⟨2, by decide⟩ (by decide)
  · -- (0, 3)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u 0 * u ⟨3, by decide⟩ - 0 + Real.sqrt β * (u 0 * ε + 0 * u ⟨3, by decide⟩) + β * 0 * ε)) = Real.sqrt β * ε * gam0B β t
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) * (u 0 * u ⟨3, by decide⟩ - 0 + Real.sqrt β * (u 0 * ε + 0 * u ⟨3, by decide⟩) + β * 0 * ε) =
        ρ (u 0) (u 1) * (u 0 * u ⟨3, by decide⟩) + (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u 0) := fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord 0) (polyGrowth_coord ⟨3, by decide⟩)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 0))),
      hoff_zero 0 ⟨3, by decide⟩ (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 0))]
    congr 1
    exact gaussExpect4_drop_tail (fun x y => ρ x y * x)
  · -- (1, 0)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u 1 * u 0 - 0 + Real.sqrt β * (u 1 * 0 + 0 * u 0) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u 1 * u 0 - 0 + Real.sqrt β * (u 1 * 0 + 0 * u 0) + β * 0 * 0) = ρ (u 0) (u 1) * (u 1 * u 0))]
    exact hoff_zero 1 0 (by decide)
  · -- (1, 1)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u 1 * u 1 - 1 + Real.sqrt β * (u 1 * 0 + 0 * u 1) + β * 0 * 0)) = lam1B β t
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u 1 * u 1 - 1 + Real.sqrt β * (u 1 * 0 + 0 * u 1) + β * 0 * 0) = ρ (u 0) (u 1) * ((u 1) ^ 2 - 1))]
    exact gaussExpect4_drop_tail (fun x y => ρ x y * (y ^ 2 - 1))
  · -- (1, 2)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u 1 * u ⟨2, by decide⟩ - 0 + Real.sqrt β * (u 1 * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u 1 * u ⟨2, by decide⟩ - 0 + Real.sqrt β * (u 1 * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0) =
      ρ (u 0) (u 1) * (u 1 * u ⟨2, by decide⟩))]
    exact hoff_zero 1 ⟨2, by decide⟩ (by decide)
  · -- (1, 3)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u 1 * u ⟨3, by decide⟩ - 0 + Real.sqrt β * (u 1 * ε + 0 * u ⟨3, by decide⟩) + β * 0 * ε)) = 0
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) * (u 1 * u ⟨3, by decide⟩ - 0 + Real.sqrt β * (u 1 * ε + 0 * u ⟨3, by decide⟩) + β * 0 * ε) =
        ρ (u 0) (u 1) * (u 1 * u ⟨3, by decide⟩) + (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u 1) := fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord 1) (polyGrowth_coord ⟨3, by decide⟩)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 1))),
      hoff_zero 1 ⟨3, by decide⟩ (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 1)),
      hodd_single 1 (by decide), mul_zero]
  · -- (2, 0)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u 0 - 0 + Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u 0) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u 0 - 0 + Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u 0) + β * 0 * 0) =
      ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u 0))]
    exact hoff_zero ⟨2, by decide⟩ 0 (by decide)
  · -- (2, 1)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u 1 - 0 + Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u 1) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u 1 - 0 + Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u 1) + β * 0 * 0) =
      ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u 1))]
    exact hoff_zero ⟨2, by decide⟩ 1 (by decide)
  · -- (2, 2)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u ⟨2, by decide⟩ - 1 + Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0)) = 0
    rw [gaussExpect_congr (fun u => by ring : ∀ u : Fin 4 → ℝ,
      ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u ⟨2, by decide⟩ - 1 + Real.sqrt β * (u ⟨2, by decide⟩ * 0 + 0 * u ⟨2, by decide⟩) + β * 0 * 0) =
      ρ (u 0) (u 1) * ((u ⟨2, by decide⟩) ^ 2 - 1))]
    exact gaussExpect4_tail_sq_sub_one ρ
  · -- (2, 3)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u ⟨3, by decide⟩ - 0 + Real.sqrt β * (u ⟨2, by decide⟩ * ε + 0 * u ⟨3, by decide⟩) + β * 0 * ε)) = 0
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u ⟨3, by decide⟩ - 0 + Real.sqrt β * (u ⟨2, by decide⟩ * ε + 0 * u ⟨3, by decide⟩) + β * 0 * ε) =
        ρ (u 0) (u 1) * (u ⟨2, by decide⟩ * u ⟨3, by decide⟩) + (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u ⟨2, by decide⟩) := fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord ⟨2, by decide⟩) (polyGrowth_coord ⟨3, by decide⟩)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord ⟨2, by decide⟩))),
      hoff_zero ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord ⟨2, by decide⟩)),
      hodd_single ⟨2, by decide⟩ (by decide), mul_zero]
  · -- (3, 0)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u 0 - 0 + Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u 0) + β * ε * 0)) = Real.sqrt β * ε * gam0B β t
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u 0 - 0 + Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u 0) + β * ε * 0) =
        ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u 0) + (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u 0) := fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord ⟨3, by decide⟩) (polyGrowth_coord 0)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 0))),
      hoff_zero ⟨3, by decide⟩ 0 (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 0))]
    congr 1
    exact gaussExpect4_drop_tail (fun x y => ρ x y * x)
  · -- (3, 1)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u 1 - 0 + Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u 1) + β * ε * 0)) = 0
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u 1 - 0 + Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u 1) + β * ε * 0) =
        ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u 1) + (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u 1) := fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord ⟨3, by decide⟩) (polyGrowth_coord 1)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 1))),
      hoff_zero ⟨3, by decide⟩ 1 (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord 1)),
      hodd_single 1 (by decide), mul_zero]
  · -- (3, 2)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u ⟨2, by decide⟩ - 0 + Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u ⟨2, by decide⟩) + β * ε * 0)) = 0
    have hsplit : ∀ u : Fin 4 → ℝ,
        ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u ⟨2, by decide⟩ - 0 + Real.sqrt β * (u ⟨3, by decide⟩ * 0 + ε * u ⟨2, by decide⟩) + β * ε * 0) =
        ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u ⟨2, by decide⟩) + (Real.sqrt β * ε) * (ρ (u 0) (u 1) * u ⟨2, by decide⟩) := fun u => by ring
    rw [gaussExpect_congr hsplit,
      gaussExpect_add (polyGrowth_mul hρ_pg4 (polyGrowth_mul (polyGrowth_coord ⟨3, by decide⟩) (polyGrowth_coord ⟨2, by decide⟩)))
        (polyGrowth_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord ⟨2, by decide⟩))),
      hoff_zero ⟨3, by decide⟩ ⟨2, by decide⟩ (by decide), zero_add,
      gaussExpect_const_mul _ (polyGrowth_mul hρ_pg4 (polyGrowth_coord ⟨2, by decide⟩)),
      hodd_single ⟨2, by decide⟩ (by decide), mul_zero]
  · -- (3, 3)
    change (gaussExpect 4 fun u => ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u ⟨3, by decide⟩ - 1 + Real.sqrt β * (u ⟨3, by decide⟩ * ε + ε * u ⟨3, by decide⟩) + β * ε * ε)) = β * ε ^ 2 * alp0B β t
    have h3 : (⟨3, by decide⟩ : Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) := rfl
    have hinner : ∀ x0 x1 : ℝ,
        gaussExpect1D (fun s => ρ x0 x1 * (s * s - 1 + Real.sqrt β * (s * ε + ε * s) + β * ε * ε)) =
          ρ x0 x1 * (β * ε ^ 2) := fun x0 x1 => by
      have hrew : (fun s : ℝ => ρ x0 x1 * (s * s - 1 + Real.sqrt β * (s * ε + ε * s) + β * ε * ε)) =
          fun s => ρ x0 x1 * (s ^ 2 - 1) + (2 * ρ x0 x1 * Real.sqrt β * ε) * s + ρ x0 x1 * (β * ε ^ 2) :=
        funext fun s => by ring
      rw [hrew]; exact hquad1d _ _ _
    have hstep : gaussExpect 4 (fun u => ρ (u 0) (u 1) * (u ⟨3, by decide⟩ * u ⟨3, by decide⟩ - 1 +
          Real.sqrt β * (u ⟨3, by decide⟩ * ε + ε * u ⟨3, by decide⟩) + β * ε * ε)) =
        gaussExpect 2 (fun u => (β * ε ^ 2) * ρ (u 0) (u 1)) := by
      simp only [gaussExpect, h3, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, hinner, gaussExpect1D_const]
      refine gaussExpect1D_congr fun x0 => gaussExpect1D_congr fun x1 => by ring
    rw [hstep, gaussExpect_const_mul (β * ε ^ 2)
      (polyGrowth_of_bounded (M := (1 - t)⁻¹) (continuous_of_prod_fin (0 : Fin 2) 1 hρ_cont) (by positivity) fun u => hρ_bd (u 0) (u 1))]
    rfl

lemma det_counterexampleB {ε β t : ℝ} (hε : 0 < ε) (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Matrix.det ((1 : Matrix (Fin 4) (Fin 4) ℝ) - (φB * t) • deltaMatrix Mode.I pB cB αB (GB ε) β t) =
      (1 - φB * t * lam1B β t) *
        ((1 - φB * t * lam0B β t) * (1 - φB * t * β * ε ^ 2 * alp0B β t) -
          (φB * t) ^ 2 * β * ε ^ 2 * (gam0B β t) ^ 2) := by
  rw [← det_conj_orth QB_orth]
  have hconj : QBᵀ * ((1 : Matrix (Fin 4) (Fin 4) ℝ) - (φB * t) • deltaMatrix Mode.I pB cB αB (GB ε) β t) * QB =
      Matrix.of ![
        ![1 - φB * t * lam0B β t, 0, 0, -(φB * t * Real.sqrt β * ε * gam0B β t)],
        ![0, 1 - φB * t * lam1B β t, 0, 0],
        ![0, 0, 1, 0],
        ![-(φB * t * Real.sqrt β * ε * gam0B β t), 0, 0, 1 - φB * t * β * ε ^ 2 * alp0B β t]
      ] := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, QB_orth, Matrix.mul_smul, Matrix.smul_mul,
      deltaMatrix_GB_conj hε hβ ht0 ht1]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hconj, det_block4]
  have hsq : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ.le
  linear_combination -(1 - φB * t * lam1B β t) * (φB * t) ^ 2 * ε ^ 2 * (gam0B β t) ^ 2 * hsq

lemma bFunc_GB_eq (ε : ℝ) {β t : ℝ} (hβ : 0 < β) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    bFunc pB (fWeight Mode.I cB αB (GB ε) β) φB t =
      φB * gaussExpect 2 (fun u =>
        let w := (coneSoftmax 1 β (u 0) (u 1)) ^ 2
        (t * w / (1 - t * w)) ^ 2) := by
  unfold bFunc mixExpect
  simp only [Fin.sum_univ_one, pB, one_mul]
  congr 1
  have htW : ∀ b g, t * fWeight Mode.I cB αB (GB ε) β b g ≤ t := fun b g => by
    have := mul_le_mul_of_nonneg_left (fWeight_le_one Mode.I cB αB (GB ε) β b g) ht0; linarith
  have hpg := polyGrowth_real_bTerm (continuous_fWeight Mode.I cB αB (GB ε) β)
    (fWeight_nonneg Mode.I cB αB (GB ε) β) (fWeight_le_one Mode.I cB αB (GB ε) β) ht0 ht1 htW 0
  have hpg_sq : PolyGrowth 4 (fun g => (t * fWeight Mode.I cB αB (GB ε) β 0 g / (1 - t * fWeight Mode.I cB αB (GB ε) β 0 g)) ^ 2) := by
    have h1 := polyGrowth_mul hpg hpg
    convert h1 using 1; ext g; rw [sq]
  rw [← gaussExpect_orth QB_orth hpg_sq]
  have hrew : ∀ u : Fin 4 → ℝ,
      (t * fWeight Mode.I cB αB (GB ε) β 0 (QB *ᵥ u) / (1 - t * fWeight Mode.I cB αB (GB ε) β 0 (QB *ᵥ u))) ^ 2 =
      (t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2 := fun u => by
    rw [fWeight_GB_QB ε hβ u]
  rw [gaussExpect_congr hrew]
  exact gaussExpect4_drop_tail (fun x y => (t * (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2)) ^ 2)

/-- Uniform bounds on `alp0B` and `gam0B` for `0 ≤ t ≤ c₀ < 1`. -/
private lemma alp0B_gam0B_bounds {β t c₀ : ℝ} (ht0 : 0 ≤ t) (htc : t ≤ c₀) (hc₀ : c₀ < 1) :
    0 ≤ alp0B β t ∧ alp0B β t ≤ (1 - c₀)⁻¹ ∧ |gam0B β t| ≤ 2 * (1 - c₀)⁻¹ := by
  have h1c : 0 < 1 - c₀ := sub_pos.mpr hc₀
  have htw : ∀ x y, t * (coneSoftmax 1 β x y) ^ 2 ≤ c₀ := fun x y =>
    (mul_le_mul htc (w1_le_one β x y) (w1_nonneg β x y) (ht0.trans htc)).trans (by linarith)
  have hqt_cont : Continuous (fun p : ℝ × ℝ => (coneSoftmax 1 β p.1 p.2) ^ 2 / (1 - t * (coneSoftmax 1 β p.1 p.2) ^ 2)) :=
    (w1_cont β).div (continuous_const.sub (continuous_const.mul (w1_cont β))) fun p =>
      ne_of_gt (by linarith [htw p.1 p.2])
  have hq_bd : ∀ x y, 0 ≤ (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2) ∧
      (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2) ≤ (1 - c₀)⁻¹ := fun x y => by
    have h1 := htw x y
    refine ⟨div_nonneg (w1_nonneg β x y) (by linarith), ?_⟩
    rw [← one_div]; exact div_le_div₀ zero_le_one (w1_le_one β x y) h1c (by linarith)
  have hpg_q : PolyGrowth 2 (fun u => (coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) :=
    polyGrowth_of_bounded (M := (1 - c₀)⁻¹) (continuous_of_prod_fin (0 : Fin 2) 1 hqt_cont) (by positivity) fun u => by
      rw [abs_of_nonneg (hq_bd (u 0) (u 1)).1]; exact (hq_bd (u 0) (u 1)).2
  refine ⟨?_, ?_, ?_⟩
  · have h := gaussExpect_mono (polyGrowth_const (q := 2) 0) hpg_q fun u => (hq_bd (u 0) (u 1)).1
    rwa [gaussExpect_const] at h
  · have h := gaussExpect_mono hpg_q (polyGrowth_const (q := 2) (1 - c₀)⁻¹) fun u => (hq_bd (u 0) (u 1)).2
    rwa [gaussExpect_const] at h
  · have hpg_u : PolyGrowth 2 (fun u : Fin 2 → ℝ => (1 - c₀)⁻¹ * ((u 0) ^ 2 + 1)) :=
      polyGrowth_const_mul _ (polyGrowth_add (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1))
    have hpt : ∀ u : Fin 2 → ℝ, |((coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) * u 0| ≤
        (1 - c₀)⁻¹ * ((u 0) ^ 2 + 1) := fun u => by
      rw [abs_mul, abs_of_nonneg (hq_bd (u 0) (u 1)).1]
      have hu : |u 0| ≤ (u 0) ^ 2 + 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (u 0 + 1)], by nlinarith [sq_nonneg (u 0 - 1)]⟩
      exact mul_le_mul (hq_bd (u 0) (u 1)).2 hu (abs_nonneg _) (by positivity)
    have h1 := gaussExpect_mono (polyGrowth_mul hpg_q (polyGrowth_coord 0)) hpg_u fun u => (le_abs_self _).trans (hpt u)
    have h2 := gaussExpect_mono (polyGrowth_const_mul (-1) hpg_u) (polyGrowth_mul hpg_q (polyGrowth_coord 0)) fun u => by
      have := (abs_le.mp (hpt u)).1; linarith
    rw [gaussExpect_const_mul (-1) hpg_u] at h2
    have hval : gaussExpect 2 (fun u : Fin 2 → ℝ => (1 - c₀)⁻¹ * ((u 0) ^ 2 + 1)) = 2 * (1 - c₀)⁻¹ := by
      rw [gaussExpect_const_mul _ (polyGrowth_add (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1)),
        gaussExpect_add (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1),
        gaussExpect_coord_sq (0 : Fin 2), gaussExpect_const]; ring
    rw [hval] at h1 h2
    dsimp only [gam0B]
    exact abs_le.mpr ⟨by linarith, h1⟩

/-- Continuity of `lam0B β`, `alp0B β`, `gam0B β` on `[0, 1/8]`. -/
private lemma counterexampleB_coeff_cont (β : ℝ) :
    ContinuousOn (lam0B β) (Set.Icc 0 (1 / 8)) ∧
    ContinuousOn (alp0B β) (Set.Icc 0 (1 / 8)) ∧
    ContinuousOn (gam0B β) (Set.Icc 0 (1 / 8)) := by
  let w : (Fin 2 → ℝ) → ℝ := fun u => (coneSoftmax 1 β (u 0) (u 1)) ^ 2
  have hw_c : Continuous w := continuous_of_prod_fin (0 : Fin 2) 1 (w1_cont β)
  have hw0 : ∀ u, 0 ≤ w u := fun u => w1_nonneg β (u 0) (u 1)
  have hw1 : ∀ u, w u ≤ 1 := fun u => w1_le_one β (u 0) (u 1)
  have hpg_q : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8), PolyGrowth 2 (fun u => w u / (1 - t * w u)) := fun t ht =>
    polyGrowth_of_bounded (M := 2)
      (hw_c.div (continuous_const.sub (continuous_const.mul hw_c)) fun u =>
        ne_of_gt (by have := mul_le_mul ht.2 (hw1 u) (hw0 u) (by norm_num); linarith))
      (by norm_num) fun u => by
        have htw : t * w u ≤ 1 / 8 := (mul_le_mul ht.2 (hw1 u) (hw0 u) (by norm_num)).trans (by norm_num)
        rw [abs_of_nonneg (div_nonneg (hw0 u) (by linarith)), div_le_iff₀ (by linarith)]; linarith [hw1 u]
  have hpt_q : ∀ t₁ ∈ Set.Icc (0 : ℝ) (1 / 8), ∀ t₂ ∈ Set.Icc (0 : ℝ) (1 / 8), ∀ u : Fin 2 → ℝ,
      |w u / (1 - t₁ * w u) - w u / (1 - t₂ * w u)| ≤ 2 * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ u => by
    have htw1 : t₁ * w u ≤ 1 / 8 := (mul_le_mul ht₁.2 (hw1 u) (hw0 u) (by norm_num)).trans (by norm_num)
    have htw2 : t₂ * w u ≤ 1 / 8 := (mul_le_mul ht₂.2 (hw1 u) (hw0 u) (by norm_num)).trans (by norm_num)
    have heq : w u / (1 - t₁ * w u) - w u / (1 - t₂ * w u) =
        (t₁ - t₂) * w u ^ 2 / ((1 - t₁ * w u) * (1 - t₂ * w u)) := by
      rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
    rw [heq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (w u)),
      abs_of_pos (mul_pos (show 0 < 1 - t₁ * w u by linarith) (show 0 < 1 - t₂ * w u by linarith))]
    have hw2 : w u ^ 2 ≤ 1 := by nlinarith [hw0 u, hw1 u]
    calc |t₁ - t₂| * w u ^ 2 / ((1 - t₁ * w u) * (1 - t₂ * w u))
        ≤ (|t₁ - t₂| * 1) / ((7 / 8) * (7 / 8)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw2 (abs_nonneg _)) (by norm_num)
            (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
      _ = (64 / 49) * |t₁ - t₂| := by ring
      _ ≤ 2 * |t₁ - t₂| := by linarith [abs_nonneg (t₁ - t₂)]
  have hpg_x2 : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2 + 1) :=
    polyGrowth_add (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1)
  have hval_x2 : gaussExpect 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2 + 1) = 2 := by
    rw [gaussExpect_add (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1),
      gaussExpect_coord_sq (0 : Fin 2), gaussExpect_const]; norm_num
  have hcont_of_lip : ∀ (f : ℝ → ℝ) (L : ℝ), 0 ≤ L →
      (∀ t₁ ∈ Set.Icc (0 : ℝ) (1 / 8), ∀ t₂ ∈ Set.Icc (0 : ℝ) (1 / 8), |f t₁ - f t₂| ≤ L * |t₁ - t₂|) →
      ContinuousOn f (Set.Icc 0 (1 / 8)) := fun f L hL hlip t₀ ht₀ => by
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun t ht hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlt : |t - t₀| * (L + 1) < ε := (lt_div_iff₀ (by positivity)).mp hdist
    nlinarith [hlip t ht t₀ ht₀, abs_nonneg (t - t₀)]
  refine ⟨hcont_of_lip _ 4 (by norm_num) fun t₁ ht₁ t₂ ht₂ => ?_,
    hcont_of_lip _ 2 (by norm_num) fun t₁ ht₁ t₂ ht₂ => ?_,
    hcont_of_lip _ 4 (by norm_num) fun t₁ ht₁ t₂ ht₂ => ?_⟩
  · have hpg_s : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u 0) ^ 2 - 1) :=
      polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1)
    unfold lam0B
    rw [← gaussExpect_sub (polyGrowth_mul (hpg_q t₁ ht₁) hpg_s) (polyGrowth_mul (hpg_q t₂ ht₂) hpg_s)]
    have hpt : ∀ u : Fin 2 → ℝ, |(w u / (1 - t₁ * w u)) * ((u 0) ^ 2 - 1) - (w u / (1 - t₂ * w u)) * ((u 0) ^ 2 - 1)| ≤
        (2 * |t₁ - t₂|) * ((u 0) ^ 2 + 1) := fun u => by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hpt_q t₁ ht₁ t₂ ht₂ u) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_nonneg _) (by positivity)
    have h1 := gaussExpect_mono (polyGrowth_sub (polyGrowth_mul (hpg_q t₁ ht₁) hpg_s) (polyGrowth_mul (hpg_q t₂ ht₂) hpg_s))
      (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2) fun u => (le_abs_self _).trans (hpt u)
    have h2 := gaussExpect_mono (polyGrowth_const_mul (-1) (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2))
      (polyGrowth_sub (polyGrowth_mul (hpg_q t₁ ht₁) hpg_s) (polyGrowth_mul (hpg_q t₂ ht₂) hpg_s)) fun u => by
      have := (abs_le.mp (hpt u)).1; linarith
    rw [gaussExpect_const_mul (2 * |t₁ - t₂|) hpg_x2, hval_x2] at h1
    rw [gaussExpect_const_mul (-1) (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2), gaussExpect_const_mul (2 * |t₁ - t₂|) hpg_x2, hval_x2] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · unfold alp0B
    rw [← gaussExpect_sub (hpg_q t₁ ht₁) (hpg_q t₂ ht₂)]
    have h1 := gaussExpect_mono (polyGrowth_sub (hpg_q t₁ ht₁) (hpg_q t₂ ht₂)) (polyGrowth_const (q := 2) (2 * |t₁ - t₂|))
      fun u => (le_abs_self _).trans (hpt_q t₁ ht₁ t₂ ht₂ u)
    have h2 := gaussExpect_mono (polyGrowth_const (q := 2) (-(2 * |t₁ - t₂|))) (polyGrowth_sub (hpg_q t₁ ht₁) (hpg_q t₂ ht₂))
      fun u => by have := (abs_le.mp (hpt_q t₁ ht₁ t₂ ht₂ u)).1; linarith
    rw [gaussExpect_const] at h1 h2
    exact abs_le.mpr ⟨h2, h1⟩
  · unfold gam0B
    rw [← gaussExpect_sub (polyGrowth_mul (hpg_q t₁ ht₁) (polyGrowth_coord 0)) (polyGrowth_mul (hpg_q t₂ ht₂) (polyGrowth_coord 0))]
    have hpt : ∀ u : Fin 2 → ℝ, |(w u / (1 - t₁ * w u)) * u 0 - (w u / (1 - t₂ * w u)) * u 0| ≤
        (2 * |t₁ - t₂|) * ((u 0) ^ 2 + 1) := fun u => by
      rw [← sub_mul, abs_mul]
      exact mul_le_mul (hpt_q t₁ ht₁ t₂ ht₂ u)
        (abs_le.mpr ⟨by nlinarith [sq_nonneg (u 0 + 1)], by nlinarith [sq_nonneg (u 0 - 1)]⟩) (abs_nonneg _) (by positivity)
    have h1 := gaussExpect_mono (polyGrowth_sub (polyGrowth_mul (hpg_q t₁ ht₁) (polyGrowth_coord 0)) (polyGrowth_mul (hpg_q t₂ ht₂) (polyGrowth_coord 0)))
      (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2) fun u => (le_abs_self _).trans (hpt u)
    have h2 := gaussExpect_mono (polyGrowth_const_mul (-1) (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2))
      (polyGrowth_sub (polyGrowth_mul (hpg_q t₁ ht₁) (polyGrowth_coord 0)) (polyGrowth_mul (hpg_q t₂ ht₂) (polyGrowth_coord 0))) fun u => by
      have := (abs_le.mp (hpt u)).1; linarith
    rw [gaussExpect_const_mul (2 * |t₁ - t₂|) hpg_x2, hval_x2] at h1
    rw [gaussExpect_const_mul (-1) (polyGrowth_const_mul (2 * |t₁ - t₂|) hpg_x2), gaussExpect_const_mul (2 * |t₁ - t₂|) hpg_x2, hval_x2] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Small-`β` outlier existence for Counterexample B (for any fixed `ε > 0`). -/
lemma counterexampleB_small_beta_nonempty {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ > 0, ∀ β : ℝ, (hβ : 0 < β) → β < β₀ →
      (effectiveRightOutliers Mode.I pB cB αB φB β (GB ε) pB_nonneg pB_sum φB_pos hβ).Nonempty := by
  have hlip_r : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ 1 → 0 ≤ s₂ → s₂ ≤ 1 →
      |s₁ ^ 2 / (1 - (1 / 8 : ℝ) * s₁ ^ 2) - s₂ ^ 2 / (1 - (1 / 8 : ℝ) * s₂ ^ 2)| ≤ 3 * |s₁ - s₂| := by
    intro s₁ s₂ h10 h11 h20 h21
    have hsq1 : s₁ ^ 2 ≤ 1 := by nlinarith
    have hsq2 : s₂ ^ 2 ≤ 1 := by nlinarith
    have hd1 : 7 / 8 ≤ 1 - (1 / 8 : ℝ) * s₁ ^ 2 := by linarith
    have hd2 : 7 / 8 ≤ 1 - (1 / 8 : ℝ) * s₂ ^ 2 := by linarith
    have heq : s₁ ^ 2 / (1 - (1 / 8 : ℝ) * s₁ ^ 2) - s₂ ^ 2 / (1 - (1 / 8 : ℝ) * s₂ ^ 2) =
        (s₁ + s₂) * (s₁ - s₂) / ((1 - (1 / 8 : ℝ) * s₁ ^ 2) * (1 - (1 / 8 : ℝ) * s₂ ^ 2)) := by
      rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]; ring
    rw [heq, abs_div, abs_mul, abs_of_nonneg (by linarith),
      abs_of_pos (mul_pos (show 0 < 1 - (1 / 8 : ℝ) * s₁ ^ 2 by linarith) (show 0 < 1 - (1 / 8 : ℝ) * s₂ ^ 2 by linarith))]
    calc (s₁ + s₂) * |s₁ - s₂| / ((1 - (1 / 8 : ℝ) * s₁ ^ 2) * (1 - (1 / 8 : ℝ) * s₂ ^ 2))
        ≤ (2 * |s₁ - s₂|) / ((7 / 8) * (7 / 8)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) (by norm_num)
            (mul_le_mul hd1 hd2 (by norm_num) (by linarith))
      _ = (128 / 49) * |s₁ - s₂| := by ring
      _ ≤ 3 * |s₁ - s₂| := by linarith [abs_nonneg (s₁ - s₂)]
  have hr_bd : ∀ β x y : ℝ,
      0 ≤ (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2) ∧
      (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2) ≤ 8 / 7 := fun β x y => by
    have hw0 := w1_nonneg β x y
    have hw1 := w1_le_one β x y
    refine ⟨div_nonneg hw0 (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]; linarith
  have hr_cont : ∀ β : ℝ, Continuous (fun p : ℝ × ℝ =>
      (coneSoftmax 1 β p.1 p.2) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2)) := fun β =>
    (w1_cont β).div (continuous_const.sub (continuous_const.mul (w1_cont β))) fun p =>
      ne_of_gt (by linarith [w1_le_one β p.1 p.2])
  -- Limit 1: bFunc(1/8) → 100/147 < 1
  have hb_lim : Tendsto (fun β => gaussExpect 2 (fun u =>
      ((1 / 8 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 49 : ℝ) / 3)) := by
    refine gaussExpect2D_cone_const_limit
      (h := fun β x y => ((1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)) ^ 2)
      (M := 1 / 49) (c₀ := 1 / 49) (by norm_num)
      (fun β _ => by
        have hrew : (fun p : ℝ × ℝ => ((1 / 8 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2 /
            (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2)) ^ 2) =
            fun p => ((1 / 8 : ℝ) * ((coneSoftmax 1 β p.1 p.2) ^ 2 /
              (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2))) ^ 2 := funext fun p => by ring
        rw [hrew]; exact (continuous_const.mul (hr_cont β)).pow 2)
      (fun β _ x y => by
        obtain ⟨hr0, hr1⟩ := hr_bd β x y
        dsimp only
        have hrew : (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2) =
            (1 / 8) * ((coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)) := by ring
        rw [hrew, abs_of_nonneg (sq_nonneg _)]; nlinarith) ?_ ?_
    · intro δ hδ ε₁ hε₁
      filter_upwards [coneSoftmax_in_cone (m := 1) zero_lt_one δ hδ (ε₁ / 3) (by positivity)] with β hβ x y hxy
      have h1 := hlip_r (coneSoftmax 1 β x y) 1 (coneSoftmax1_pos β x y).le (coneSoftmax1_le_one β x y) zero_le_one le_rfl
      have h2 := hβ x y hxy
      set r := (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)
      obtain ⟨hr0, hr1⟩ := hr_bd β x y
      have h1' : |r - 8 / 7| ≤ 3 * |coneSoftmax 1 β x y - 1| := by
        dsimp only [r]; norm_num at h1 ⊢; exact h1
      have h2' : |coneSoftmax 1 β x y - 1| ≤ ε₁ / 3 := by simpa using h2
      have hrew : ((1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)) ^ 2 - 1 / 49 =
          ((1 / 64 : ℝ) * (r + 8 / 7)) * (r - 8 / 7) := by dsimp only [r]; ring
      rw [hrew, abs_mul, abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg (r - 8 / 7)]
    · intro δ hδ ε₁ hε₁
      filter_upwards [coneSoftmax_out_cone (m := 1) zero_lt_one δ hδ (ε₁ / 3) (by positivity)] with β hβ x y hxy
      have h1 := hlip_r (coneSoftmax 1 β x y) 0 (coneSoftmax1_pos β x y).le (coneSoftmax1_le_one β x y) le_rfl zero_le_one
      have h2 := hβ x y hxy
      set r := (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)
      obtain ⟨hr0, hr1⟩ := hr_bd β x y
      have h1' : r ≤ 3 * |coneSoftmax 1 β x y| := by
        have : |r| ≤ 3 * |coneSoftmax 1 β x y| := by dsimp only [r]; norm_num at h1 ⊢; exact h1
        rwa [abs_of_nonneg hr0] at this
      have hrew : ((1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)) ^ 2 =
          (1 / 64 : ℝ) * r ^ 2 := by dsimp only [r]; ring
      rw [hrew, abs_of_nonneg (by positivity)]
      nlinarith
  -- Limit 2: lam0B β (1/8) → (8/7) * √3 / (2 Z_G²)
  have hlam_lim : Tendsto (fun β => lam0B β (1 / 8)) (𝓝[>] (0 : ℝ)) (𝓝 ((8 / 7 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2))) := by
    refine gaussExpect2D_cone_limit
      (h := fun β x y => (coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2))
      (M := 8 / 7) (c₀ := 8 / 7) (by norm_num)
      (fun β _ => hr_cont β)
      (fun β _ x y => by obtain ⟨hr0, hr1⟩ := hr_bd β x y; rw [abs_of_nonneg hr0]; exact hr1)
      (fun δ hδ ε₁ hε₁ => by
        filter_upwards [coneSoftmax_in_cone (m := 1) zero_lt_one δ hδ (ε₁ / 3) (by positivity)] with β hβ x y hxy
        have h1 := hlip_r (coneSoftmax 1 β x y) 1 (coneSoftmax1_pos β x y).le (coneSoftmax1_le_one β x y) zero_le_one le_rfl
        have h2 : |coneSoftmax 1 β x y - 1| ≤ ε₁ / 3 := by simpa using hβ x y hxy
        have h1' : |(coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2) - 8 / 7| ≤
            3 * |coneSoftmax 1 β x y - 1| := by norm_num at h1 ⊢; exact h1
        linarith)
      (fun δ hδ ε₁ hε₁ => by
        filter_upwards [coneSoftmax_out_cone (m := 1) zero_lt_one δ hδ (ε₁ / 3) (by positivity)] with β hβ x y hxy
        have h1 := hlip_r (coneSoftmax 1 β x y) 0 (coneSoftmax1_pos β x y).le (coneSoftmax1_le_one β x y) le_rfl zero_le_one
        have h1' : |(coneSoftmax 1 β x y) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β x y) ^ 2)| ≤
            3 * |coneSoftmax 1 β x y| := by norm_num at h1 ⊢; exact h1
        linarith [hβ x y hxy])
  have hb_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ),
      φB * gaussExpect 2 (fun u =>
        ((1 / 8 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - (1 / 8 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) < 1 := by
    have hlim' := hb_lim.const_mul φB
    have hlt : φB * ((1 / 49 : ℝ) / 3) < 1 := by norm_num [φB]
    exact hlim'.eventually (Iio_mem_nhds hlt)
  have hlam_ev : ∀ᶠ β in 𝓝[>] (0 : ℝ), 1 < φB * (1 / 8) * lam0B β (1 / 8) := by
    have hlim' := hlam_lim.const_mul (φB * (1 / 8))
    have hgt : 1 < (φB * (1 / 8)) * ((8 / 7 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2)) := by
      have heq : (φB * (1 / 8)) * ((8 / 7 : ℝ) * Real.sqrt 3 / (2 * gaussZ ^ 2)) = 50 * Real.sqrt 3 / (7 * gaussZ ^ 2) := by
        dsimp only [φB]; ring
      rw [heq]; exact counterexampleB_ratio_gt_one
    exact hlim'.eventually (Ioi_mem_nhds hgt)
  have hboth := hb_ev.and hlam_ev
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hboth
  obtain ⟨β₀', hβ₀', hβ₀'_prop⟩ := hboth
  set β₀ : ℝ := min β₀' (1 / (50 * ε ^ 2))
  have hβ₀ : 0 < β₀ := lt_min hβ₀' (by positivity)
  refine ⟨β₀, hβ₀, fun β hβ hβ_lt => ?_⟩
  have hdist : dist β 0 < β₀' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hβ]
    exact hβ_lt.trans_le (min_le_left _ _)
  obtain ⟨hB_lt1, hlam_gt1⟩ := hβ₀'_prop hdist hβ
  have hB1 : bFunc pB (fWeight Mode.I cB αB (GB ε) β) φB (1 / 8) < 1 := by
    rw [bFunc_GB_eq ε hβ (by norm_num) (by norm_num)]; exact hB_lt1
  let gB : ℝ → ℝ := fun t =>
    (1 - φB * t * lam0B β t) * (1 - φB * t * β * ε ^ 2 * alp0B β t) -
      (φB * t) ^ 2 * β * ε ^ 2 * (gam0B β t) ^ 2
  have hgB_cont : ContinuousOn gB (Set.Icc 0 (1 / 8)) := by
    obtain ⟨hc1, hc2, hc3⟩ := counterexampleB_coeff_cont β
    have h1 : ContinuousOn (fun t : ℝ => 1 - φB * t * lam0B β t) (Set.Icc 0 (1 / 8)) :=
      continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul hc1)
    have h2 : ContinuousOn (fun t : ℝ => 1 - φB * t * β * ε ^ 2 * alp0B β t) (Set.Icc 0 (1 / 8)) :=
      continuousOn_const.sub (((((continuousOn_const.mul continuousOn_id).mul continuousOn_const).mul continuousOn_const).mul hc2))
    have h3 : ContinuousOn (fun t : ℝ => (φB * t) ^ 2 * β * ε ^ 2 * (gam0B β t) ^ 2) (Set.Icc 0 (1 / 8)) :=
      ((((continuousOn_const.mul continuousOn_id).pow 2).mul continuousOn_const).mul continuousOn_const).mul (hc3.pow 2)
    exact (h1.mul h2).sub h3
  have hgB0 : gB 0 = 1 := by simp [gB]
  have hgB1 : gB (1 / 8) < 0 := by
    have halp := (alp0B_gam0B_bounds (β := β) (t := 1 / 8) (c₀ := 1 / 8) (by norm_num) le_rfl (by norm_num)).2.1
    have hβ_eps : β * ε ^ 2 < 1 / 50 := by
      have hlt : β < 1 / (50 * ε ^ 2) := hβ_lt.trans_le (min_le_right _ _)
      have h1 := (lt_div_iff₀ (by positivity : 0 < 50 * ε ^ 2)).mp hlt
      linarith
    have ha3 : 1 / 2 < 1 - φB * (1 / 8) * β * ε ^ 2 * alp0B β (1 / 8) := by
      have hhalp : alp0B β (1 / 8) ≤ 8 / 7 := by norm_num at halp; exact halp
      have hmul : β * ε ^ 2 * alp0B β (1 / 8) ≤ (1 / 50) * (8 / 7) :=
        mul_le_mul hβ_eps.le hhalp (alp0B_gam0B_bounds (β := β) (t := 1 / 8) (c₀ := 1 / 8) (by norm_num) le_rfl (by norm_num)).1 (by norm_num)
      have hφ : φB = 100 := rfl
      rw [hφ]; linarith
    have ha0 : 1 - φB * (1 / 8) * lam0B β (1 / 8) < 0 := by linarith
    have hc2 : 0 ≤ (φB * (1 / 8)) ^ 2 * β * ε ^ 2 * (gam0B β (1 / 8)) ^ 2 := by positivity
    dsimp only [gB]; nlinarith
  have hmem0 : (0 : ℝ) ∈ Set.Icc (gB (1 / 8)) (gB 0) := ⟨hgB1.le, by linarith [hgB0]⟩
  obtain ⟨t_star, ht_mem, ht_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 8) hgB_cont hmem0
  have ht_pos : 0 < t_star := lt_of_le_of_ne ht_mem.1 fun h0 => by rw [← h0, hgB0] at ht_eq; norm_num at ht_eq
  have ht_lt : t_star < 1 / 8 := lt_of_le_of_ne ht_mem.2 fun h1 => by rw [h1] at ht_eq; linarith
  refine ⟨zZero pB (fWeight Mode.I cB αB (GB ε) β) φB β t_star, ?_⟩
  rw [zZero_mem_effectiveRightOutliers_iff Mode.I pB cB αB φB β t_star (1 / 8) (1 / 8) (GB ε) pB_nonneg pB_sum φB_pos hβ
    ht_pos ht_lt (by norm_num)
    (fun b g => by linarith [fWeight_le_one Mode.I cB αB (GB ε) β b g]) hB1]
  rw [det_counterexampleB hε hβ ht_pos.le (by linarith)]
  have hfac : (1 - φB * t_star * lam0B β t_star) * (1 - φB * t_star * β * ε ^ 2 * alp0B β t_star) -
      (φB * t_star) ^ 2 * β * ε ^ 2 * (gam0B β t_star) ^ 2 = 0 := ht_eq
  rw [hfac, mul_zero]

/-- Leaf 1 for large-`β` Counterexample B: `bFunc(9/10) > 1` (independent of `ε`). -/
private lemma counterexampleB_large_beta_bFunc :
    ∃ β_b > 0, ∀ β : ℝ, 0 < β → β_b ≤ β →
      ∀ ε : ℝ, 1 < bFunc pB (fWeight Mode.I cB αB (GB ε) β) φB (9 / 10) := by
  have hlim_gt1 : 1 < φB * ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 := by
    dsimp only [φB]; norm_num
  set gap : ℝ := φB * ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 - 1
  have hgap : 0 < gap := sub_pos.mpr hlim_gt1
  let B_b : ℝ := 82
  set R_b : ℝ := Real.sqrt (4 * φB * B_b / gap) + 1
  have hRb : 0 < R_b := by positivity
  have htail_b : φB * (2 * B_b / R_b ^ 2) < gap / 2 := by
    have hR2 : 4 * φB * B_b / gap < R_b ^ 2 := by
      have h1 : Real.sqrt (4 * φB * B_b / gap) < R_b := by dsimp only [R_b]; linarith
      have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity [φB_pos])] at h2
    rw [div_lt_iff₀ hgap] at hR2
    rw [mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hRb)]
    nlinarith [φB_pos]
  set ε_b : ℝ := gap / (4 * φB)
  have hεb : 0 < ε_b := by positivity [φB_pos]
  have hβ_b_ev : ∀ᶠ β in atTop, ∀ x y : ℝ, |x| ≤ R_b → |y| ≤ R_b →
      |coneSoftmax 1 β x y - (1 + 2 : ℝ)⁻¹| ≤ ε_b / 400 :=
    coneSoftmax_large_beta (m := 1) le_rfl R_b hRb (ε_b / 400) (by positivity)
  rw [Filter.eventually_atTop] at hβ_b_ev
  obtain ⟨β_b, hβ_b⟩ := hβ_b_ev
  refine ⟨max β_b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun β hβ hβ_ge ε => ?_⟩
  have hcs_b := hβ_b β ((le_max_left _ _).trans hβ_ge)
  rw [bFunc_GB_eq ε hβ (by norm_num) (by norm_num)]
  let F : ℝ → ℝ → ℝ := fun x y =>
    ((9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2)) ^ 2 -
    ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2
  have hq_cont : Continuous (fun p : ℝ × ℝ =>
      (9 / 10 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2)) :=
    (continuous_const.mul (w1_cont β)).div
      (continuous_const.sub (continuous_const.mul (w1_cont β))) fun p =>
        ne_of_gt (by linarith [w1_le_one β p.1 p.2])
  have hq_sq_cont : Continuous (fun p : ℝ × ℝ =>
      ((9 / 10 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β p.1 p.2) ^ 2)) ^ 2) :=
    hq_cont.pow 2
  have hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hq_sq_cont.sub continuous_const
  have hglob : ∀ x y, |F x y| ≤ B_b := fun x y => by
    have hw0 := w1_nonneg β x y
    have hw1 := w1_le_one β x y
    have h1 : 0 ≤ (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2) :=
      div_nonneg (by linarith) (by linarith)
    have h2 : (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2) ≤ 9 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hc : ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 = 1 / 81 := by norm_num
    dsimp only [F, B_b]; rw [hc, abs_le]; constructor <;> nlinarith
  have hcomp : ∀ x y, |x| ≤ R_b → |y| ≤ R_b → |F x y| ≤ ε_b := fun x y hx hy => by
    have hcs := hcs_b x y hx hy
    have h13 : (1 + 2 : ℝ)⁻¹ = 1 / 3 := by norm_num
    rw [h13] at hcs
    have hs0 := (coneSoftmax1_pos β x y).le
    have hs1 := coneSoftmax1_le_one β x y
    have hw0 := w1_nonneg β x y
    have hw1 := w1_le_one β x y
    have hw_diff : |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| ≤ 2 * |coneSoftmax 1 β x y - 1 / 3| := by
      have hrew : (coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ) = (coneSoftmax 1 β x y + 1 / 3) * (coneSoftmax 1 β x y - 1 / 3) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    set a1 := (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2)
    set a2 := (9 / 10 : ℝ) * (1 / 9 : ℝ) / (1 - (9 / 10 : ℝ) * (1 / 9 : ℝ))
    have ha1_0 : 0 ≤ a1 := div_nonneg (by linarith) (by linarith)
    have ha1_9 : a1 ≤ 9 := by dsimp only [a1]; rw [div_le_iff₀ (by linarith)]; linarith
    have ha2_val : a2 = 1 / 9 := by dsimp only [a2]; norm_num
    have hdiff_a : |a1 - a2| ≤ 10 * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| := by
      have heq : a1 - a2 = (9 / 10 : ℝ) * ((coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)) /
          ((1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2) * (1 - (9 / 10 : ℝ) * (1 / 9 : ℝ))) := by
        dsimp only [a1, a2]; rw [div_sub_div _ _ (ne_of_gt (by linarith)) (ne_of_gt (by norm_num))]; ring
      rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 10),
        abs_of_pos (mul_pos (show 0 < 1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2 by linarith)
          (show 0 < 1 - (9 / 10 : ℝ) * (1 / 9 : ℝ) by norm_num))]
      calc (9 / 10 : ℝ) * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| /
              ((1 - (9 / 10 : ℝ) * (coneSoftmax 1 β x y) ^ 2) * (1 - (9 / 10 : ℝ) * (1 / 9 : ℝ)))
          ≤ (9 / 10 : ℝ) * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| / ((1 / 10) * (9 / 10)) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num)
              (mul_le_mul (by linarith) (by norm_num) (by norm_num) (by linarith))
        _ = 10 * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| := by ring
    dsimp only [F]; change |a1 ^ 2 - a2 ^ 2| ≤ ε_b
    rw [show a1 ^ 2 - a2 ^ 2 = (a1 + a2) * (a1 - a2) by ring, abs_mul,
      abs_of_nonneg (by rw [ha2_val]; linarith only [ha1_0])]
    have h1 : |a1 - a2| ≤ ε_b / 20 := by
      calc |a1 - a2| ≤ 10 * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| := hdiff_a
        _ ≤ 10 * (2 * |coneSoftmax 1 β x y - 1 / 3|) := by linarith only [hw_diff]
        _ ≤ 10 * (2 * (ε_b / 400)) := by linarith only [hcs]
        _ = ε_b / 20 := by ring
    calc (a1 + a2) * |a1 - a2| ≤ 10 * (ε_b / 20) :=
          mul_le_mul (by rw [ha2_val]; linarith only [ha1_9]) h1 (abs_nonneg _) (by norm_num)
      _ = ε_b / 2 := by ring
      _ ≤ ε_b := by linarith only [hεb]
  have hbd := (gaussExpect2_bounds_of_compact hFc (by norm_num : (0 : ℝ) ≤ B_b) hεb.le hRb hglob hcomp).1
  have hpg_sq : PolyGrowth 2 (fun u => ((9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
      (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) :=
    polyGrowth_of_bounded (M := 81) (continuous_of_prod_fin (0 : Fin 2) 1 hq_sq_cont) (by norm_num) fun u => by
      have hw0 := w1_nonneg β (u 0) (u 1)
      have hw1 := w1_le_one β (u 0) (u 1)
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : 0 ≤ (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2) :=
        div_nonneg (by linarith) (by linarith)
      have h2 : (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2) ≤ 9 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith
  have hsub_eq : gaussExpect 2 (fun u => F (u 0) (u 1)) =
      gaussExpect 2 (fun u => ((9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
        (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) -
      ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 := by
    dsimp only [F]; rw [gaussExpect_sub hpg_sq (polyGrowth_const _), gaussExpect_const]
  rw [hsub_eq] at hbd
  have hlow := (abs_le.mp hbd).1
  have hmul := mul_le_mul_of_nonneg_left hlow φB_pos.le
  have hφ_ε : φB * ε_b = gap / 4 := by dsimp only [ε_b]; field_simp [φB_pos.ne']
  have hmul' : -(φB * ε_b) - φB * (2 * B_b / R_b ^ 2) ≤
      φB * gaussExpect 2 (fun u => ((9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
        (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) -
      φB * ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 := by
    have h1 : φB * -(ε_b + 2 * B_b / R_b ^ 2) = -(φB * ε_b) - φB * (2 * B_b / R_b ^ 2) := by ring
    have h2 : φB * (gaussExpect 2 (fun u => ((9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
        (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) -
        ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2) =
      φB * gaussExpect 2 (fun u => ((9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2 /
        (1 - (9 / 10 : ℝ) * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) ^ 2) -
      φB * ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 := by ring
    linarith only [hmul, h1, h2]
  have hgap_def : φB * ((9 / 10 : ℝ) * (1 / 9) / (1 - (9 / 10 : ℝ) * (1 / 9))) ^ 2 = 1 + gap := by
    dsimp only [gap]; ring
  dsimp only
  linarith only [hmul', htail_b, hφ_ε, hgap, hgap_def]

/-- Leaf 2 for large-`β` Counterexample B: `|lam0B|, |lam1B| < 1/400` uniformly in `t ∈ [0, 9/10]`. -/
private lemma counterexampleB_large_beta_lam :
    ∃ β_l > 0, ∀ β : ℝ, 0 < β → β_l ≤ β →
      ∀ t : ℝ, 0 ≤ t → t ≤ 9 / 10 → |lam0B β t| < 1 / 400 ∧ |lam1B β t| < 1 / 400 := by
  let η_l : ℝ := 1 / 400
  let B_l : ℝ := 20
  set R_l : ℝ := Real.sqrt (24 * B_l / η_l) + 1
  have hRl : 0 < R_l := by positivity
  have htail_l : 6 * B_l / R_l ^ 2 < η_l / 4 := by
    have hR2 : 24 * B_l / η_l < R_l ^ 2 := by
      have h1 : Real.sqrt (24 * B_l / η_l) < R_l := by dsimp only [R_l]; linarith
      have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h2
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < η_l)] at hR2
    rw [div_lt_iff₀ (sq_pos_of_pos hRl)]
    dsimp only [B_l, η_l] at hR2 ⊢; linarith
  have hβ_l_ev : ∀ᶠ β in atTop, ∀ x y : ℝ, |x| ≤ R_l → |y| ≤ R_l →
      |coneSoftmax 1 β x y - (1 + 2 : ℝ)⁻¹| ≤ η_l / 2000 :=
    coneSoftmax_large_beta (m := 1) le_rfl R_l hRl (η_l / 2000) (by positivity)
  rw [Filter.eventually_atTop] at hβ_l_ev
  obtain ⟨β_l, hβ_l⟩ := hβ_l_ev
  refine ⟨max β_l 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun β _ hβ_ge t ht0 ht9 => ?_⟩
  have hcs_l := hβ_l β ((le_max_left _ _).trans hβ_ge)
  let c_t : ℝ := (1 / 9 : ℝ) / (1 - t * (1 / 9 : ℝ))
  let F : ℝ → ℝ → ℝ := fun x y =>
    (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2) - c_t
  have htw_le : ∀ x y, t * (coneSoftmax 1 β x y) ^ 2 ≤ 9 / 10 := fun x y =>
    (mul_le_mul ht9 (w1_le_one β x y) (w1_nonneg β x y) (by norm_num)).trans (by norm_num)
  have htc_le : t * (1 / 9 : ℝ) ≤ 1 / 10 := by linarith
  have hqt_cont : Continuous (fun p : ℝ × ℝ =>
      (coneSoftmax 1 β p.1 p.2) ^ 2 / (1 - t * (coneSoftmax 1 β p.1 p.2) ^ 2)) :=
    (w1_cont β).div (continuous_const.sub (continuous_const.mul (w1_cont β))) fun p =>
      ne_of_gt (by linarith [htw_le p.1 p.2])
  have hFc : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hqt_cont.sub continuous_const
  have hglob : ∀ x y, |F x y| ≤ B_l := fun x y => by
    have hw0 := w1_nonneg β x y
    have hw1 := w1_le_one β x y
    have htw := htw_le x y
    have h1 : 0 ≤ (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2) := div_nonneg hw0 (by linarith)
    have h2 : (coneSoftmax 1 β x y) ^ 2 / (1 - t * (coneSoftmax 1 β x y) ^ 2) ≤ 10 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : 0 ≤ c_t := div_nonneg (by norm_num) (by linarith only [htc_le])
    have h4 : c_t ≤ 10 := by dsimp only [c_t]; rw [div_le_iff₀ (by linarith only [htc_le])]; linarith only [htc_le]
    dsimp only [F, B_l]; rw [abs_le]; constructor <;> linarith
  have hcomp : ∀ x y, |x| ≤ R_l → |y| ≤ R_l → |F x y| ≤ η_l / 8 := fun x y hx hy => by
    have hcs := hcs_l x y hx hy
    have h13 : (1 + 2 : ℝ)⁻¹ = 1 / 3 := by norm_num
    rw [h13] at hcs
    have hs0 := (coneSoftmax1_pos β x y).le
    have hs1 := coneSoftmax1_le_one β x y
    have htw := htw_le x y
    have hw_diff : |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| ≤ 2 * |coneSoftmax 1 β x y - 1 / 3| := by
      have hrew : (coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ) = (coneSoftmax 1 β x y + 1 / 3) * (coneSoftmax 1 β x y - 1 / 3) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hd1 : 1 / 10 ≤ 1 - t * (coneSoftmax 1 β x y) ^ 2 := by linarith only [htw]
    have hd2 : 1 / 10 ≤ 1 - t * (1 / 9 : ℝ) := by linarith only [htc_le]
    have heq : F x y = ((coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)) /
        ((1 - t * (coneSoftmax 1 β x y) ^ 2) * (1 - t * (1 / 9 : ℝ))) := by
      dsimp only [F, c_t]; rw [div_sub_div _ _ (ne_of_gt (by linarith only [hd1])) (ne_of_gt (by linarith only [hd2]))]; ring
    rw [heq, abs_div, abs_of_pos (mul_pos (show 0 < 1 - t * (coneSoftmax 1 β x y) ^ 2 by linarith only [hd1]) (show 0 < 1 - t * (1 / 9 : ℝ) by linarith only [hd2]))]
    calc |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| /
            ((1 - t * (coneSoftmax 1 β x y) ^ 2) * (1 - t * (1 / 9 : ℝ)))
        ≤ |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| / ((1 / 10) * (1 / 10)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (mul_le_mul hd1 hd2 (by norm_num) (by linarith only [hd1]))
      _ = 100 * |(coneSoftmax 1 β x y) ^ 2 - (1 / 9 : ℝ)| := by ring
      _ ≤ 200 * |coneSoftmax 1 β x y - 1 / 3| := by linarith only [hw_diff]
      _ ≤ 200 * (η_l / 2000) := by linarith only [hcs]
      _ ≤ η_l / 8 := by dsimp only [η_l]; norm_num
  have hbd := gaussExpect2_bounds_of_compact hFc (by norm_num : (0 : ℝ) ≤ B_l) (by positivity : (0 : ℝ) ≤ η_l / 8) hRl hglob hcomp
  have hpg_r : PolyGrowth 2 (fun u => (coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) :=
    polyGrowth_of_bounded (M := 10) (continuous_of_prod_fin (0 : Fin 2) 1 hqt_cont) (by norm_num) fun u => by
      have hw0 := w1_nonneg β (u 0) (u 1)
      have hw1 := w1_le_one β (u 0) (u 1)
      have htw := htw_le (u 0) (u 1)
      rw [abs_of_nonneg (div_nonneg hw0 (by linarith)), div_le_iff₀ (by linarith)]; linarith
  have hzero_j : ∀ j : Fin 2, gaussExpect 2 (fun u => c_t * ((u j) ^ 2 - 1)) = 0 := fun j => by
    have hpg_j : PolyGrowth 2 (fun u : Fin 2 → ℝ => (u j) ^ 2 - 1) :=
      polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) j) (polyGrowth_coord (q := 2) j)) (polyGrowth_const 1)
    rw [gaussExpect_const_mul c_t hpg_j,
      gaussExpect_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) j) (polyGrowth_coord (q := 2) j)) (polyGrowth_const 1),
      gaussExpect_coord_sq j, gaussExpect_const]; ring
  have heq0 : gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 0) ^ 2 - 1)) = lam0B β t := by
    have hrew : ∀ u : Fin 2 → ℝ, F (u 0) (u 1) * ((u 0) ^ 2 - 1) =
        ((coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) * ((u 0) ^ 2 - 1) -
        c_t * ((u 0) ^ 2 - 1) := fun u => by dsimp only [F]; ring
    rw [gaussExpect_congr hrew, gaussExpect_sub
      (polyGrowth_mul hpg_r (polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1)))
      (polyGrowth_const_mul c_t (polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 0) (polyGrowth_coord (q := 2) 0)) (polyGrowth_const 1))),
      hzero_j 0, sub_zero]; rfl
  have heq1 : gaussExpect 2 (fun u => F (u 0) (u 1) * ((u 1) ^ 2 - 1)) = lam1B β t := by
    have hrew : ∀ u : Fin 2 → ℝ, F (u 0) (u 1) * ((u 1) ^ 2 - 1) =
        ((coneSoftmax 1 β (u 0) (u 1)) ^ 2 / (1 - t * (coneSoftmax 1 β (u 0) (u 1)) ^ 2)) * ((u 1) ^ 2 - 1) -
        c_t * ((u 1) ^ 2 - 1) := fun u => by dsimp only [F]; ring
    rw [gaussExpect_congr hrew, gaussExpect_sub
      (polyGrowth_mul hpg_r (polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q := 2) 1)) (polyGrowth_const 1)))
      (polyGrowth_const_mul c_t (polyGrowth_sub (by simpa [sq] using polyGrowth_mul (polyGrowth_coord (q := 2) 1) (polyGrowth_coord (q := 2) 1)) (polyGrowth_const 1))),
      hzero_j 1, sub_zero]; rfl
  rw [heq0] at hbd
  rw [heq1] at hbd
  exact ⟨by linarith [hbd.2.1], by linarith [hbd.2.2]⟩

/-- **Strictly Positive-Definite Non-Degenerate Refutation for `O_I`:**
There exists a strictly positive-definite feasible Gram matrix `G ≻ 0` (realized with distinct
orthonormal parameters `x_j` and nonzero class mean `μ_1 ≠ 0`) with `C, k ≥ 1`, `p_b > 0`,
`∑ p_b = 1`, `φ > 0` that refutes BOTH the small-SNR no-outlier regime AND SNR-monotonicity
for `O_I`. -/
theorem disproof_O_I_posDef :
    ∃ (C k : ℕ) (p : Fin k → ℝ) (c : Fin k → Fin C) (α : Fin C) (φ : ℝ)
      (G : Matrix (Fin (C + k)) (Fin (C + k)) ℝ)
      (hp_pos : ∀ b, 0 < p b) (hp_sum : ∑ b, p b = 1) (hφ : 0 < φ),
      1 ≤ C ∧ 1 ≤ k ∧ IsFeasibleGram G ∧ IsPosDefMat G ∧
      (∃ (d : ℕ) (x : Matrix (Fin d) (Fin C) ℝ) (μ : Matrix (Fin d) (Fin k) ℝ),
        G = (joinCols x μ)ᵀ * joinCols x μ ∧ ∀ b, (fun r => μ r b) ≠ 0) ∧
      (∃ β₀ > 0, ∀ β (hβ : 0 < β), β < β₀ →
        (effectiveRightOutliers Mode.I p c α φ β G (fun b => (hp_pos b).le) hp_sum hφ hβ).Nonempty) ∧
      (¬ ∃ β₀ > 0, ∀ β (hβ : 0 < β), β < β₀ →
        effectiveRightOutliers Mode.I p c α φ β G (fun b => (hp_pos b).le) hp_sum hφ hβ = ∅) ∧
      (∃ β₁ β₂ : ℝ, ∃ (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂), β₁ < β₂ ∧
        (effectiveRightOutliers Mode.I p c α φ β₁ G (fun b => (hp_pos b).le) hp_sum hφ hβ₁).Nonempty ∧
        effectiveRightOutliers Mode.I p c α φ β₂ G (fun b => (hp_pos b).le) hp_sum hφ hβ₂ = ∅) := by
  obtain ⟨β_b, hβ_b, hb_prop⟩ := counterexampleB_large_beta_bFunc
  obtain ⟨β_l, hβ_l, hl_prop⟩ := counterexampleB_large_beta_lam
  set β₂ : ℝ := max β_b β_l
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ_b (le_max_left _ _)
  set ε : ℝ := (10000 * (Real.sqrt β₂ + 1))⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hB9 : 1 < bFunc pB (fWeight Mode.I cB αB (GB ε) β₂) φB (9 / 10) :=
    hb_prop β₂ hβ₂ (le_max_left _ _) ε
  have hlam_small : ∀ t : ℝ, 0 ≤ t → t ≤ 9 / 10 → |lam0B β₂ t| < 1 / 400 ∧ |lam1B β₂ t| < 1 / 400 :=
    hl_prop β₂ hβ₂ (le_max_right _ _)
  have hempty_β₂ : effectiveRightOutliers Mode.I pB cB αB φB β₂ (GB ε) pB_nonneg pB_sum φB_pos hβ₂ = ∅ := by
    have hβε2 : β₂ * ε ^ 2 ≤ 1 / 100000000 := by
      have h1 : Real.sqrt β₂ * ε ≤ 1 / 10000 := by
        dsimp only [ε]; rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Real.sqrt_nonneg β₂]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt hβ₂.le] at h2
      norm_num at h2 ⊢; exact h2
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx_mem
    have hx_gt : sSup (effectiveBulkLaw Mode.I pB cB αB φB β₂ (GB ε) pB_nonneg pB_sum φB_pos hβ₂).support < x := hx_mem.2.2
    have hbdd := (effectiveBulkLaw_support_bounded Mode.I pB cB αB φB β₂ (GB ε) pB_nonneg pB_sum φB_pos hβ₂).1
    set t := -(effectiveBulkLaw Mode.I pB cB αB φB β₂ (GB ε) pB_nonneg pB_sum φB_pos hβ₂).stieltjesReal x / (β₂ * φB)
    have ht_pos : 0 < t := div_pos (neg_pos.mpr
      ((effectiveBulkLaw Mode.I pB cB αB φB β₂ (GB ε) pB_nonneg pB_sum φB_pos hβ₂).stieltjesReal_neg hbdd hx_gt))
      (mul_pos hβ₂ φB_pos)
    have ht_lt9 : t < 9 / 10 := effectiveBulkLaw_t_lt_of_bFunc_gt_one Mode.I pB cB αB φB β₂ (9 / 10) (9 / 10) (GB ε)
      pB_nonneg pB_sum φB_pos hβ₂ (by norm_num) (by norm_num)
      (fun b g => by linarith [fWeight_le_one Mode.I cB αB (GB ε) β₂ b g]) hB9 x hx_gt
    have hdet0 := (mem_effectiveRightOutliers_iff_det_delta Mode.I pB cB αB φB β₂ x (9 / 10) (GB ε)
      pB_nonneg pB_sum φB_pos hβ₂ hx_gt (by norm_num)
      (fun b g => by change t * fWeight Mode.I cB αB (GB ε) β₂ b g ≤ 9 / 10
                     exact (mul_le_mul ht_lt9.le (fWeight_le_one Mode.I cB αB (GB ε) β₂ b g)
                       (fWeight_nonneg Mode.I cB αB (GB ε) β₂ b g) (by norm_num)).trans (by norm_num))).mp hx_mem
    rw [det_counterexampleB hε hβ₂ ht_pos.le (by linarith)] at hdet0
    obtain ⟨hl0, hl1⟩ := hlam_small t ht_pos.le ht_lt9.le
    obtain ⟨halp0, halp1, hgam⟩ := alp0B_gam0B_bounds (β := β₂) (t := t) (c₀ := 9 / 10) ht_pos.le ht_lt9.le (by norm_num)
    have hφt_le : φB * t ≤ 90 := by dsimp only [φB]; linarith
    have ha0 : 3 / 4 < 1 - φB * t * lam0B β₂ t := by
      have : |φB * t * lam0B β₂ t| < 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos φB_pos, abs_of_pos ht_pos]
        have h1 : (φB * t) * |lam0B β₂ t| ≤ 90 * |lam0B β₂ t| := mul_le_mul_of_nonneg_right hφt_le (abs_nonneg _)
        linarith
      linarith [(abs_lt.mp this).2]
    have ha1 : 3 / 4 < 1 - φB * t * lam1B β₂ t := by
      have : |φB * t * lam1B β₂ t| < 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos φB_pos, abs_of_pos ht_pos]
        have h1 : (φB * t) * |lam1B β₂ t| ≤ 90 * |lam1B β₂ t| := mul_le_mul_of_nonneg_right hφt_le (abs_nonneg _)
        linarith
      linarith [(abs_lt.mp this).2]
    have ha3 : 3 / 4 < 1 - φB * t * β₂ * ε ^ 2 * alp0B β₂ t := by
      have halp10 : alp0B β₂ t ≤ 10 := by norm_num at halp1; exact halp1
      have h1 : (β₂ * ε ^ 2) * alp0B β₂ t ≤ (1 / 100000000) * 10 :=
        mul_le_mul hβε2 halp10 halp0 (by norm_num)
      have h2 : (φB * t) * ((β₂ * ε ^ 2) * alp0B β₂ t) ≤ 90 * ((1 / 100000000) * 10) :=
        mul_le_mul hφt_le h1 (by positivity) (by norm_num)
      linarith [show φB * t * β₂ * ε ^ 2 * alp0B β₂ t = (φB * t) * ((β₂ * ε ^ 2) * alp0B β₂ t) by ring]
    have hc2 : (φB * t) ^ 2 * β₂ * ε ^ 2 * (gam0B β₂ t) ^ 2 < 1 / 4 := by
      have hgam20 : |gam0B β₂ t| ≤ 20 := by norm_num at hgam; exact hgam
      have hgam_sq : (gam0B β₂ t) ^ 2 ≤ 400 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hgam20 2
        rw [sq_abs] at this; norm_num at this; exact this
      have hφt2 : (φB * t) ^ 2 ≤ 8100 := by
        have := pow_le_pow_left₀ (mul_nonneg φB_pos.le ht_pos.le) hφt_le 2
        norm_num at this; exact this
      have h1 : (β₂ * ε ^ 2) * (gam0B β₂ t) ^ 2 ≤ (1 / 100000000) * 400 :=
        mul_le_mul hβε2 hgam_sq (sq_nonneg _) (by norm_num)
      have h2 : (φB * t) ^ 2 * ((β₂ * ε ^ 2) * (gam0B β₂ t) ^ 2) ≤ 8100 * ((1 / 100000000) * 400) :=
        mul_le_mul hφt2 h1 (by positivity) (by norm_num)
      linarith [show (φB * t) ^ 2 * β₂ * ε ^ 2 * (gam0B β₂ t) ^ 2 = (φB * t) ^ 2 * ((β₂ * ε ^ 2) * (gam0B β₂ t) ^ 2) by ring]
    have hblock : 0 < (1 - φB * t * lam0B β₂ t) * (1 - φB * t * β₂ * ε ^ 2 * alp0B β₂ t) -
        (φB * t) ^ 2 * β₂ * ε ^ 2 * (gam0B β₂ t) ^ 2 := by
      have hprod : (3 / 4 : ℝ) * (3 / 4) < (1 - φB * t * lam0B β₂ t) * (1 - φB * t * β₂ * ε ^ 2 * alp0B β₂ t) :=
        mul_lt_mul'' ha0 ha3 (by norm_num) (by norm_num)
      linarith
    have hpos_det : 0 < (1 - φB * t * lam1B β₂ t) *
        ((1 - φB * t * lam0B β₂ t) * (1 - φB * t * β₂ * ε ^ 2 * alp0B β₂ t) -
          (φB * t) ^ 2 * β₂ * ε ^ 2 * (gam0B β₂ t) ^ 2) := mul_pos (by linarith) hblock
    linarith
  obtain ⟨β₀, hβ₀, hsmall⟩ := counterexampleB_small_beta_nonempty hε
  refine ⟨3, 1, pB, cB, αB, φB, GB ε, pB_pos, pB_sum, φB_pos, by omega, by omega,
    isFeasibleGram_GB ε, isPosDefMat_GB hε, ⟨4, xB, μB ε, GB_eq_gram ε, μB_col_ne_zero hε⟩,
    ⟨β₀, hβ₀, hsmall⟩, ?_, ?_⟩
  · rintro ⟨β₁, hβ₁, hempty⟩
    set β := min β₀ β₁ / 2
    have hβ_pos : 0 < β := by dsimp only [β]; positivity [lt_min hβ₀ hβ₁]
    have hne := hsmall β hβ_pos (by dsimp only [β]; linarith [min_le_left β₀ β₁])
    have he := hempty β hβ_pos (by dsimp only [β]; linarith [min_le_right β₀ β₁])
    rw [he] at hne; exact Set.not_nonempty_empty hne
  · set β₁ := min β₀ β₂ / 2
    have hβ₁ : 0 < β₁ := by dsimp only [β₁]; positivity [lt_min hβ₀ hβ₂]
    exact ⟨β₁, β₂, hβ₁, hβ₂, by dsimp only [β₁]; linarith [min_le_right β₀ β₂],
      hsmall β₁ hβ₁ (by dsimp only [β₁]; linarith [min_le_left β₀ β₂]), hempty_β₂⟩

end CounterexampleB_PosDef

end SolveAll.SmallSNRMonotonicity

