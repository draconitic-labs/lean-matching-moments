module

public import Matching.FilledTies

/-!
# Exact matching rank from a tight ordinary rank bound
-/

@[expose] public section
noncomputable section
open Finset Polynomial
namespace BipartiteRank.Filled

open Layers
variable {N q : ℕ} {E : Fin N → Fin N → Prop} [DecidableRel E]
variable {R C B : Finset (Fin N)}

theorem Block.leading (b : Block E R C q) (bs : BasisRows (adjacency E) B)
    (h : (adjacency E).rank + q = N+1) :
    (signed E (X : Polynomial (Polynomial ℤ)) (Polynomial.C X) (q.choose 2)).coeff
       (weight (powers B)) =
    (Nat.multinomial univ (powers B) : Polynomial ℤ) *
      (matrix E (X : Polynomial ℤ) (powers B)).det := by
  rw [expansion,finsetSum_coeff]
  have term (k : Fin N → ℕ) :
      ((Nat.multinomial univ k : Polynomial (Polynomial ℤ)) *
        (matrix E (Polynomial.C (X : Polynomial ℤ)) k).det * X^weight k).coeff (weight (powers B)) =
      if weight (powers B) = weight k then
        (Nat.multinomial univ k : Polynomial ℤ) * (matrix E (X : Polynomial ℤ) k).det else 0 := by
    rw [mapped_det,← map_natCast (Polynomial.C : Polynomial ℤ →+* Polynomial (Polynomial ℤ)),
      ← map_mul,coeff_C_mul_X_pow]
  simp_rw [term]
  have hmem : powers B ∈ piAntidiag univ (q.choose 2) :=
    mem_piAntidiag.mpr ⟨powers_total bs h,fun i _ ↦ mem_univ _⟩
  rw [sum_eq_single_of_mem (powers B) hmem]
  · rw [ite_eq_left rfl]
  · intro k hk hne
    split
    next hw =>
      by_cases hn : (matrix E (X : Polynomial ℤ) k).det = 0
      · rw [hn,mul_zero]
      exact (hne (b.unique bs h hn (mem_piAntidiag.mp hk).1 hw)).elim
    next => rfl

theorem Block.first (b : Block E R C q) (h : (adjacency E).rank + q = N+1) :
    g E (q.choose 2) ≠ 0 := by
  obtain ⟨B,bs⟩ := exists_basisRows (adjacency E)
  intro hz
  let u : Fin 2 → Polynomial (Polynomial ℤ) := fun i ↦
    if i = 0 then X else Polynomial.C X
  have h0 := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom _) u) hz
  have hv : signed E (X : Polynomial (Polynomial ℤ)) (Polynomial.C X) (q.choose 2) = 0 := by
    rw [g_signed] at h0
    simpa only [signed,map_sum,map_mul,map_intCast,map_pow,MvPolynomial.eval₂Hom_X',
      show u 0 = X by rfl,show u 1 = Polynomial.C X by rfl,map_zero] using h0
  have hcoeff := b.leading bs h
  rw [hv,coeff_zero] at hcoeff
  have hpos : (Nat.multinomial univ (powers B) : Polynomial ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'
  exact mul_ne_zero hpos (b.nonsingular bs h) hcoeff.symm

/-- A filled rectangle with excess q > 0 gives exact matching rank
q choose 2 if and only if ordinary rational rank attains its maximum
permitted by this rectangle. No perfect matching is assumed. -/
theorem Block.exact_iff (b : Block E R C q) :
    rank E = (q.choose 2 : ℕ∞) ↔ (adjacency E).rank + q = N + 1 := by
  constructor
  · intro h
    have hl := b.lower
    rw [h,ENat.natCast_le_natCast] at hl
    have := b.upper
    omega
  · intro h
    refine le_antisymm (rank_le_of_ne E le_rfl (b.first h)) ?_
    exact le_trans (ENat.natCast_le_natCast.mpr (Nat.le_add_right _ _)) b.lower

/-- The challenge bound for all tight filled rectangles. -/
theorem Block.challenge (b : Block E R C q) (h : (adjacency E).rank + q = N+1) :
    rank E ≤ ((N * (N - 1) / 2 : ℕ) : ℕ∞) := by
  rw [b.exact_iff.mpr h,← Nat.choose_two_right,ENat.natCast_le_natCast]
  have := b.count
  exact Nat.choose_le_choose 2 (by omega)

end BipartiteRank.Filled
