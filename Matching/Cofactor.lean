module

public import Matching.Separation

/-!
# Separating the first row in the signed moment
-/

@[expose] public section
noncomputable section
namespace BipartiteRank.Front

open Finset

open Layers Layers.Plan

variable {n : ℕ}

def total (k : Fin n → ℕ) := ∑ i, k i

/-- Row zero contributes nothing to the X weight. The other row labels start at one. -/
def cost (k : Fin n → ℕ) := weight k + total k

def restP (k : Fin (n+1) → ℕ) (i : Fin n) := k i.succ

def join (s : ℕ) (k : Fin n → ℕ) : Fin (n+1) → ℕ := Fin.cons s k

@[simp] theorem rest_join (s : ℕ) (k : Fin n → ℕ) : restP (join s k) = k := by
  ext
  simp [restP, join]

@[simp] theorem join_zero (s : ℕ) (k : Fin n → ℕ) : join s k 0 = s := by
  simp [join]

theorem cost_rest (k : Fin (n+1) → ℕ) : weight k = cost (restP k) := by
  unfold weight cost total restP
  rw [Fin.sum_univ_succ]
  simp [weight,add_mul,sum_add_distrib]

theorem total_rest (k : Fin (n+1) → ℕ) : total k = k 0 + total (restP k) :=
  Fin.sum_univ_succ k

@[simp] theorem total_join (s : ℕ) (k : Fin n → ℕ) : total (join s k) = s + total k := by
  rw [total_rest, join_zero, rest_join]

theorem rebuild (k : Fin (n+1) → ℕ) :
    join (total k - total (restP k)) (restP k) = k := by
  rw [total_rest, Nat.add_sub_cancel]
  funext i
  cases i using Fin.cases <;> simp [join,restP]

theorem multi_join (s : ℕ) (k : Fin n → ℕ) :
    Nat.multinomial univ (join s k) =
    (s + total k).choose (total k) * Nat.multinomial univ k := by
  apply Nat.mul_left_cancel
    (show 0 < ∏ i, (join s k i).factorial from
      prod_pos fun _ _ ↦ Nat.factorial_pos _)
  rw [Nat.multinomial_spec, show ∑ i, join s k i = s + total k from total_join _ _,
    Fin.prod_univ_succ, join_zero]
  have h : (∏ i : Fin n, (join s k i.succ).factorial) = ∏ i, (k i).factorial := by
    simp [join]
  rw [h]
  calc
    _ = _ := (Nat.add_choose_mul_factorial_mul_factorial s (total k)).symm
    _ = _ := by
      have e : (∏ i, (k i).factorial) * Nat.multinomial univ k = (total k).factorial :=
        Nat.multinomial_spec _ _
      rw [← e]
      ac_rfl

variable (E : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel E]

def minor (j : Fin (n+1)) (i l : Fin n) := E i.succ (j.succAbove l)

instance minorDec (j : Fin (n+1)) : DecidableRel (minor E j) :=
  fun i l ↦ inferInstanceAs (Decidable (E i.succ (j.succAbove l)))

def point (y : ℚ) (j : Fin (n+1)) (l : Fin n) := y ^ (j.succAbove l).val

theorem point_injective {y : ℚ} (hy : 1 < y) (j : Fin (n+1)) :
    Function.Injective (point y j) :=
  (pow_right_strictMono₀ hy).injective.comp
    (Fin.val_injective.comp Fin.succAbove_right_injective)

def co (y : ℚ) (j : Fin (n+1)) (k : Fin n → ℕ) : ℚ :=
  if E 0 j then (-1)^j.val * (At.atMatrix (minor E j) (point y j) k).det else 0

theorem split_row (y : ℚ) (k : Fin (n+1) → ℕ) :
    (matrix E y k).det = ∑ j, co E y j (restP k) * (y^j.val)^(k 0) := by
  rw [Matrix.det_succ_row_zero]
  apply sum_congr rfl
  intro j _
  have he : (matrix E y k).submatrix Fin.succ j.succAbove =
      At.atMatrix (minor E j) (point y j) (restP k) := by
    ext i l
    by_cases h : E i.succ (j.succAbove l) <;>
      simp [matrix, At.atMatrix, minor, restP, point, pow_mul,h]
  rw [he]
  by_cases h : E 0 j
  · simp only [co,ite_eq_left h,matrix,Matrix.of_apply,pow_mul]
    ring
  · simp [co,matrix,h]

end BipartiteRank.Front
