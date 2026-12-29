module
public import Matching.ContactMatrix
public import Matching.Rectangle

/-!
# The matching bound for two distinct neighborhoods on either side

The two neighborhoods can overlap arbitrarily. Neither type need
contain the other. The row and column labels are fixed throughout.
-/

@[expose] public section
noncomputable section
namespace BipartiteRank
open Finset Polynomial
open Layers Layers.Plan

variable {N : ℕ} (E : Fin N → Fin N → Prop) [DecidableRel E]

/-- A nonzero determinant with unique row weight among surviving terms
of its total degree gives a nonzero signed matching moment. -/
theorem nonzero_of_weight (m : Fin N → ℕ)
    (hm : (matrix E (2:ℚ) m).det ≠ 0)
    (hu : ∀ k : Fin N → ℕ, (matrix E (2:ℚ) k).det ≠ 0 →
      ∑ i, k i = ∑ i, m i → weight m = weight k → k = m) :
    g E (∑ i, m i) ≠ 0 := by
  let d := ∑ i, m i
  let u : Fin 2 → Polynomial ℚ := fun i ↦ if i = 0 then X else C 2
  intro hz
  have h0 := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom _) u) hz
  have hv : signed E (X : Polynomial ℚ) (C 2) d = 0 := by
    rw [g_signed] at h0
    simpa only [signed,map_sum,map_mul,map_intCast,map_pow,MvPolynomial.eval₂Hom_X',
      show u 0 = X by rfl,show u 1 = C 2 by rfl,map_zero,d] using h0
  have hh := congrArg (fun p : Polynomial ℚ ↦ p.coeff (weight m)) hv
  simp only [expansion,finsetSum_coeff,coeff_zero] at hh
  have term (k : Fin N → ℕ) :
      ((Nat.multinomial univ k : Polynomial ℚ) *
        (matrix E (C (2:ℚ)) k).det * X^weight k).coeff (weight m) =
      if weight m = weight k then
        (Nat.multinomial univ k : ℚ) * (matrix E (2:ℚ) k).det else 0 := by
    rw [mapped_det,← map_natCast (Polynomial.C : ℚ →+* Polynomial ℚ),
      ← map_mul,coeff_C_mul_X_pow]
  simp_rw [term] at hh
  have hmem : m ∈ piAntidiag univ d := mem_piAntidiag.mpr ⟨rfl,fun i _ ↦ mem_univ _⟩
  rw [sum_eq_single_of_mem m hmem] at hh
  · rw [ite_eq_left rfl] at hh
    have hp : (Nat.multinomial univ m : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
    exact mul_ne_zero hp hm hh
  · intro k hk hne
    split
    next hw =>
      by_cases h : (matrix E (2:ℚ) k).det = 0
      · rw [h,mul_zero]
      exact (hne (hu k h (mem_piAntidiag.mp hk).1 hw)).elim
    next => rfl

/-- At most two row neighborhoods, including identical or empty classes. -/
theorem rank_two_types (c : Fin N → Bool) (B : Bool → Fin N → Prop)
    (hc : ∀ i j, E i j ↔ B (c i) j)
    (hpm : ∃ σ : Perm N, IsPerfectMatching E σ) :
    rank E ≤ ((N * (N - 1) / 2 : ℕ) : ℕ∞) := by
  classical
  obtain ⟨σ,pm⟩ := hpm
  have cv := covers B c σ (fun i ↦ (hc _ _).mp (pm i))
  obtain ⟨r,h⟩ := contact (capacity_sum c) cv (power_step B)
  apply rank_le_of_ne E (bound c r)
  apply nonzero_of_weight E _ (attained E B c hc h cv)
  intro k hd
  exact Plan.unique c r (allowed E B c hc h hd)

/-- Symmetric result for the columns, by inverting the matching. -/
theorem rank_two_column_types (c : Fin N → Bool) (B : Bool → Fin N → Prop)
    (hc : ∀ i j, E i j ↔ B (c j) i)
    (hpm : ∃ σ : Perm N, IsPerfectMatching E σ) :
    rank E ≤ ((N * (N - 1) / 2 : ℕ) : ℕ∞) := by
  rw [rank_swap]
  apply rank_two_types _ c B (fun i j ↦ hc j i)
  obtain ⟨σ,h⟩ := hpm
  exact ⟨σ⁻¹,fun i ↦ by simpa [Equiv.Perm.coe_inv] using h (σ⁻¹ i)⟩

end BipartiteRank
