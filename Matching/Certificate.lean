module

public import Matching.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic

/-!
# Soundness of finite moment certificates

Each test records an exponent and a point of evaluation. A certificate
expresses the indicator of each class of permutations as a weighted sum
of signed tests. The modulus can be smaller than N factorial.
-/

@[expose] public section
noncomputable section
open Finset MvPolynomial
namespace BipartiteRank

variable {N p d : ℕ} {I B : Type*} [Fintype I] [DecidableEq B]

structure Test (p d : ℕ) where
  degree : ℕ
  bound : degree ≤ d
  point : Fin 2 → ZMod p

def Test.value (t : Test p d) (π : Perm N) : ZMod p :=
  (Equiv.Perm.sign π : ℤ) • (∑ i : Fin N,
    t.point 0 ^ i.val * t.point 1 ^ (π i).val) ^ t.degree

variable (E : Fin N → Fin N → Prop) [DecidableRel E]

theorem Test.sum (t : Test p d) :
    (∑ π ∈ matchings E, t.value π) =
      eval₂Hom (Int.castRingHom (ZMod p)) t.point (g E t.degree) := by
  simp only [g, Test.value, f, map_sum, map_zsmul, map_pow, map_mul, eval₂Hom_X']

theorem rank_le_of_certificate
    (hpm : ∃ π, IsPerfectMatching E π)
    (t : I → Test p d) (w : I → B → ZMod p) (classOf : Perm N → B)
    (hsize : ∀ b, (univ.filter fun π ↦ classOf π = b).card < p)
    (hcert : ∀ π b, (∑ i, w i b * (t i).value π) = if classOf π = b then 1 else 0) :
    rank E ≤ (d : ℕ∞) := by
  apply rank_le_of_contradiction
  intro hz
  obtain ⟨ρ,hρ⟩ := hpm
  let b := classOf ρ
  let S := (matchings E).filter fun π ↦ classOf π = b
  have hp : 0 < S.card :=
    card_pos.mpr ⟨ρ, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hρ⟩, rfl⟩⟩
  have hlt : S.card < p :=
    lt_of_le_of_lt (card_le_card <| filter_subset_filter _ (subset_univ _)) (hsize b)
  have hval : (S.card : ZMod p) = 0 := by
    calc
      _ = ∑ π ∈ matchings E, (if classOf π = b then 1 else 0 : ZMod p) := by
        rw [← sum_filter]
        simp [S]
      _ = ∑ π ∈ matchings E, ∑ i, w i b * (t i).value π :=
        sum_congr rfl fun π _ ↦ (hcert π b).symm
      _ = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro i _
        rw [← mul_sum, Test.sum, hz _ (t i).bound, map_zero, mul_zero]
  have h := congrArg ZMod.val hval
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at h
  exact hp.ne' h

end BipartiteRank
