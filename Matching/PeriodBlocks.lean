module

public import Matching.PeriodLayer
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# The diagonal blocks at a root of unity
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Period

variable {R : Type*} [CommRing R]

open Matrix
variable {p k a : ℕ}

def cost (p n : ℕ) := ∑ i : Fin n, i.val / p

theorem block_div (hp : 0 < p) (a : ℕ) (hk : k ≤ p) (i : Fin k) :
    (p*a+i.val)/p = a := by
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (i.isLt.trans_le hk),zero_add]

theorem block_mod (p a : ℕ) (hk : k ≤ p) (i : Fin k) :
    (p*a+i.val)%p = i.val := by
  rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (i.isLt.trans_le hk)]

theorem cost_add (hp : 0 < p) (a : ℕ) (hk : k ≤ p) :
    cost p (p*a+k) = cost p (p*a) + a*k := by
  unfold cost
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd,block_div hp a hk]
  simp [Nat.mul_comm]

theorem add_pairs (m k : ℕ) :
    (m+k).choose 2 = m.choose 2 + m*k + k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,Nat.choose_succ_succ' (m+k) 1, Nat.choose_succ_succ' k 1,
        Nat.choose_one_right,Nat.choose_one_right,ih]
    ring

theorem budget_mul (hp : 0 < p) (a : ℕ) :
    (p*a).choose 2 = p * cost p (p*a) + a * p.choose 2 := by
  induction a with
  | zero => simp [cost]
  | succ a ih =>
    rw [Nat.mul_succ,add_pairs,cost_add hp a le_rfl,ih]
    ring

theorem budget (hp : 0 < p) (a : ℕ) (hk : k ≤ p) :
    (p*a+k).choose 2 = p * cost p (p*a+k) + a * p.choose 2 + k.choose 2 := by
  rw [add_pairs,cost_add hp a hk,budget_mul hp]
  ring

variable (B : ℕ → ℕ → Prop) [DecidableRel B]

def block (k : ℕ) (z : R) : Matrix (Fin k) (Fin k) R :=
  .of fun j i => if B i.val j.val then z^(i.val*j.val) else 0

theorem upper_zero (hp : 0 < p) (hk : k ≤ p) (z : R) (j : Fin (p*a)) (i : Fin k) :
    lower B p (p*a+k) z (j.castAdd k) (i.natAdd (p*a)) = 0 := by
  have h : j.val/p < a := (Nat.div_lt_iff_lt_mul hp).mpr (j.isLt.trans_eq (Nat.mul_comm p a))
  simp [lower,block_div hp a hk,step_lt p _ _ _ h]

theorem diag_eq (hp : 0 < p) (a : ℕ) (hk : k ≤ p) (z : R) (j i : Fin k) :
    lower B p (p*a+k) z (j.natAdd (p*a)) (i.natAdd (p*a)) =
      ((p:R)^a • block B k z) j i := by
  simp [lower,tile,block,block_div hp a hk,block_mod p a hk,step_self,
    Matrix.smul_apply,mul_comm,mul_ite]

theorem lower_add (hp : 0 < p) (a : ℕ) (hk : k ≤ p) (z : R) :
    (lower B p (p*a+k) z).det =
      (lower B p (p*a) z).det * ((p:R)^(a*k) * (block B k z).det) := by
  let M := lower B p (p*a+k) z
  let C : Matrix (Fin k) (Fin (p*a)) R :=
    M.submatrix (Fin.natAdd (p*a)) (Fin.castAdd k)
  have he : M.submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (lower B p (p*a) z) 0 C ((p:R)^a • block B k z) := by
    ext j i
    rcases j with j|j <;> rcases i with i|i <;>
      simp only [submatrix_apply,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
        fromBlocks_apply₁₁,fromBlocks_apply₂₁,fromBlocks_apply₁₂,fromBlocks_apply₂₂]
    · rfl
    · exact upper_zero B hp hk z j i
    · rfl
    · exact diag_eq B hp a hk z j i
  change M.det = _
  rw [←det_submatrix_equiv_self (@finSumFinEquiv (p*a) k) M,he,det_fromBlocks_zero₁₂,
    det_smul,Fintype.card_fin,pow_mul]

theorem lower_mul (hp : 0 < p) (a : ℕ) (z : R) :
    (lower B p (p*a) z).det =
      (p:R)^cost p (p*a) * (block B p z).det^a := by
  induction a with
  | zero => simp [Matrix.det_fin_zero,cost]
  | succ a ih =>
    rw [Nat.mul_succ,lower_add B hp a le_rfl,cost_add hp a le_rfl,ih,pow_add,pow_succ]
    ring

theorem evaluate (hp : 0 < p) (a : ℕ) (hk : k ≤ p) {z : R} (hz : z^p = 1) :
    (core B p (p*a+k) z).det =
      (p:R)^cost p (p*a+k) * (block B p z).det^a * (block B k z).det := by
  rw [core_det B hp hz,lower_add B hp a hk,lower_mul B hp,cost_add hp a hk,pow_add]
  ring

end BipartiteRank.Period
