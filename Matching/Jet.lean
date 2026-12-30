module

public import Matching.Hermite
public import Matching.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

/-!
# Matching polynomials whose values coincide at a point

Specialize along any polynomial path, optionally removing a common
translation and a common nonzero polynomial factor. Group paths by
their constant term and test their first few Taylor coefficients.
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Jet

open Polynomial Finset
open scoped Polynomial

variable {N : ℕ}
abbrev P := ℚ[X]

def path (x y : P) (π : Perm N) : P :=
  ∑ i, x^i.val * y^(π i).val

def height (z : Perm N → P) (π : Perm N) := (z π).coeff 0

variable (E : Fin N → Fin N → Prop) [DecidableRel E]
variable {x y a b : P} {z : Perm N → P} {d k r j : ℕ}

def block (z : Perm N → P) (h : ℚ) :=
  (matchings E).filter fun π ↦ height z π = h

def data (z : Perm N → P) (k : ℕ) (h : ℚ) (i : ℕ) : ℚ :=
  (∑ π ∈ block E z h, (Equiv.Perm.sign π : ℤ) • (z π - C h)^i).coeff k

theorem high (z : Perm N → P) (h : ℚ) {i : ℕ} (hi : k < i) :
    data E z k h i = 0 := by
  unfold data
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro π hπ
  have hv : X ∣ z π - C h := by
    have e := (mem_filter.mp hπ).2
    rw [X_dvd_iff, coeff_sub, coeff_C_zero]
    exact sub_eq_zero.mpr e
  obtain ⟨m,hm⟩ := hv
  simp [hm, mul_pow, zsmul_eq_mul, coeff_X_pow_mul', Nat.not_le.mpr hi]

theorem normalized (h : ∀ π ∈ matchings E, a * z π = path x y π + b)
    (ha : a ≠ 0) (hz : ∀ m ≤ d, g E m = 0) (m : ℕ) (hm : m ≤ d) :
    ∑ π ∈ matchings E, (Equiv.Perm.sign π : ℤ) • z π ^ m = 0 := by
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom P) (fun i : Fin 2 ↦ if i = 0 then x else y)
  have e (π : Perm N) : ev (f π) = path x y π := by
    simp [ev, f, path]
  have v (i : ℕ) (hi : i ≤ d) :
      ∑ π ∈ matchings E, (Equiv.Perm.sign π : ℤ) • path x y π ^ i = 0 := by
    simpa only [g, map_sum, map_zsmul, map_pow, e, map_zero] using congrArg ev (hz i hi)
  apply mul_left_cancel₀ (pow_ne_zero m ha)
  rw [mul_zero, Finset.mul_sum]
  calc
    _ = ∑ π ∈ matchings E, (Equiv.Perm.sign π : ℤ) • (path x y π + b)^m := by
      apply sum_congr rfl
      intro π hπ
      rw [← h π hπ, mul_pow, ← mul_smul_comm]
    _ = 0 := by
      simp only [add_pow, Finset.smul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro i hi
      simp only [← smul_mul_assoc, ← Finset.sum_mul, v i (by have := mem_range.mp hi; omega),
        zero_mul]

theorem test_zero (h : ∀ π ∈ matchings E, a * z π = path x y π + b)
    (ha : a ≠ 0) (hz : ∀ m ≤ d, g E m = 0) (p : P) (hp : p.natDegree ≤ d) :
    ∑ π ∈ matchings E, (Equiv.Perm.sign π : ℤ) • p.comp (z π) = 0 := by
  conv_lhs => enter [2,π,2,1]; rw [p.as_sum_range_C_mul_X_pow]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, Finset.smul_sum, ← mul_smul_comm]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← Finset.mul_sum, normalized E h ha hz i (by have := mem_range.mp hi; omega), mul_zero]

theorem spread (z : Perm N → P) (p : P) (k : ℕ) (h : ℚ) :
    (∑ π ∈ block E z h, (Equiv.Perm.sign π : ℤ) • p.comp (z π)).coeff k =
      ∑ i ∈ range (p.natDegree+1), (taylor h p).coeff i * data E z k h i := by
  have e (π : Perm N) : p.comp (z π) =
      ∑ i ∈ range (p.natDegree+1), C ((taylor h p).coeff i) * (z π-C h)^i := by
    have a := (taylor h p).as_sum_range_C_mul_X_pow
    rw [natDegree_taylor] at a
    calc
      _ = (taylor h p).comp (z π-C h) := by
        rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel]
      _ = _ := by
        conv_lhs => lhs; rw [a]
        simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  simp only [e, Finset.smul_sum, ← mul_smul_comm]
  rw [sum_comm, finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, coeff_C_mul]
  rfl

/-- For each height h, all nonzero entries of the selected data row lie in
[r,r+w(h)). We charge one degree per entry in these intervals, with the
initial r paid only once. Heights with w(h)=0 cost nothing. -/
theorem rank (z : Perm N → P) (s : Finset ℚ) (w : ℚ → ℕ)
    (h : ∀ π ∈ matchings E, a * z π = path x y π + b) (ha : a ≠ 0)
    (hs : ∀ π ∈ matchings E, height z π ∈ s)
    (width : ∀ c ∈ s, ∀ i, data E z k c i ≠ 0 → r ≤ i ∧ i < r+w c)
    {c : ℚ} (hc : c ∈ s) (hj : w c = j+1)
    (hn : data E z k c (r+j) ≠ 0) (hd : r + ∑ t ∈ s, w t ≤ d+1) :
    BipartiteRank.rank E ≤ (d : ℕ∞) := by
  apply rank_le_of_contradiction
  intro hz
  obtain ⟨p,deg,ne,unique⟩ := Hermite.separate (r := r) hc hj
  have pdeg : p.natDegree ≤ d := by omega
  have eq := test_zero E h ha hz p pdeg
  rw [← Finset.sum_fiberwise_of_maps_to hs] at eq
  apply_fun (fun u : P ↦ u.coeff k) at eq
  change (∑ t ∈ s, ∑ π ∈ block E z t, (Equiv.Perm.sign π : ℤ) • p.comp (z π)).coeff k = (0 : P).coeff k at eq
  rw [finsetSum_coeff, coeff_zero] at eq
  simp only [spread] at eq
  have loc (t : ℚ) (ht : t ∈ s) (i : ℕ)
      (hi : (taylor t p).coeff i * data E z k t i ≠ 0) : t = c ∧ i = r+j := by
    obtain ⟨e₁,e₂⟩ := mul_ne_zero_iff.mp hi
    obtain ⟨hr,hu⟩ := width t ht i e₂
    have hj' := unique t ht (i-r) (by omega) (by rwa [Nat.add_sub_of_le hr])
    exact ⟨hj'.1, by omega⟩
  have hmem : r+j ∈ range (p.natDegree+1) := by
    rw [mem_range]
    by_contra! hlt
    exact ne (coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega))
  rw [sum_eq_single_of_mem c hc (by
    intro t ht htc
    exact sum_eq_zero fun i _ ↦ by
      by_contra hf
      exact htc (loc t ht i hf).1),
    sum_eq_single_of_mem (r+j) hmem (by
      intro i _ hi
      by_contra hf
      exact hi (loc c hc i hf).2)] at eq
  exact (mul_ne_zero ne hn) eq

end BipartiteRank.Jet
