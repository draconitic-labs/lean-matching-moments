module

public import Matching.Mask
public import Matching.MinusEnergy
import Mathlib.Tactic

/-!
# One omitted frequency

Average the energy in one extra row over all the nontrivial roots.
For a column of d ones the extra contribution sums to d(p-d).
-/

@[expose] public section
noncomputable section
open Matrix Finset

namespace BipartiteRank.Fourier
variable {n : ℕ}

theorem card_roots (hp : (n+1).Prime) :
    (primitiveRoots (n+1) ℂ).card = n := by
  rw [Complex.card_primitiveRoots,Nat.totient_prime hp,Nat.add_sub_cancel]

theorem nonzero_frequency (hp : (n+1).Prime) {z : ℂ}
    (hz : IsPrimitiveRoot z (n+1)) (i : Fin n) :
    IsPrimitiveRoot (z^(i.val+1)) (n+1) := by
  apply (hz.pow_iff_coprime hp.pos _).mpr
  have h : Nat.Coprime (n+1) (i.val+1) :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  exact h.symm

theorem sum_roots (hp : (n+1).Prime) {z : ℂ} (hz : IsPrimitiveRoot z (n+1))
    (f : ℂ → ℝ) :
    (∑ a : Fin (n+1), f (z^a.val)) =
    f 1 + ∑ v ∈ primitiveRoots (n+1) ℂ, f v := by
  classical
  let u (a : Fin n) := z^(a.val+1)
  have inj : Function.Injective u := by
    intro i j he
    have h := hz.pow_inj (i:=i.val+1) (j:=j.val+1) (by omega) (by omega) he
    exact Fin.ext (by omega)
  have eq : univ.image u = primitiveRoots (n+1) ℂ := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨a,_,rfl⟩ := mem_image.mp hv
      exact (mem_primitiveRoots hp.pos).mpr (nonzero_frequency hp hz a)
    · simp [card_image_of_injective _ inj,card_roots hp]
  rw [← eq, sum_image inj.injOn, Fin.sum_univ_succ]
  simp only [u,Fin.val_zero,pow_zero,Fin.val_succ]

theorem moment_sum (hp : (n+1).Prime) (i : Fin n) (s : Finset (Fin n)) :
    (∑ z ∈ primitiveRoots (n+1) ℂ, ‖∑ j ∈ s, (z^(i.val+1))^j.val‖^2)
    = (s.card:ℝ) * ((n:ℝ)+1-s.card) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (↑(n+1 : ℕ) : ℂ))
  have hz : IsPrimitiveRoot z (n+1) := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  let S : Finset (Fin (n+1)) := s.map Fin.castSuccEmb
  let v (j : Fin (n+1)) : ℂ := if j ∈ S then 1 else 0
  have e : energy v = s.card := by
    have c : S.card = s.card := card_map _
    simp [energy,v,apply_ite,c]
  have h := energy_frame (nonzero_frequency hp hz i) v
  rw [e] at h
  have q (a : Fin (n+1)) :
      (frame (n+1) (z^(i.val+1)) *ᵥ v) a =
        ∑ j ∈ s, ((z^a.val)^(i.val+1))^j.val := by
    simp only [frame,mulVec,dotProduct,of_apply,v,mul_ite,mul_one,mul_zero,← sum_filter,
      filter_mem_eq_inter,univ_inter]
    unfold S
    rw [sum_map]
    apply sum_congr rfl
    intro j _
    change (z^(i.val+1))^(j.val*a.val) = _
    simp only [← pow_mul]
    congr 1
    ring
  unfold energy at h
  simp only [q] at h
  rw [sum_roots hp hz (fun u => ‖∑ j ∈ s, (u^(i.val+1))^j.val‖^2)] at h
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast,
    Nat.cast_add,Nat.cast_one] at h
  nlinarith

variable (E : Fin n → Fin n → Prop) [DecidableRel E]

def extraAt (z : ℂ) := extra (masked E z) (fun j => z^j.val)

theorem one_column (hp : (n+1).Prime) (i : Fin n) :
    (∑ z ∈ primitiveRoots (n+1) ℂ,
      ((∑ j, ‖masked E z j i‖^2) + ‖∑ j, z^j.val * masked E z j i‖^2)) ≤
    n*((n:ℝ)+1) := by
  classical
  let s := univ.filter (fun j => E i j)
  have h (z : ℂ) (hz : z ∈ primitiveRoots (n+1) ℂ) :
      (∑ j, ‖masked E z j i‖^2) + ‖∑ j, z^j.val * masked E z j i‖^2 =
      (s.card : ℝ) + ‖∑ j ∈ s, (z^(i.val+1))^j.val‖^2 := by
    have hu := ((mem_primitiveRoots hp.pos).mp hz).norm'_eq_one hp.ne_zero
    congr 1
    · unfold s
      rw [← sum_boole]
      apply sum_congr rfl
      intro j _
      by_cases hx : E i j <;> simp [hx,masked,frame,hu]
    · unfold s
      rw [sum_filter]
      congr 2
      apply sum_congr rfl
      intro j _
      by_cases hx : E i j
      · simp only [masked,of_apply,hx,ite_true,frame,← pow_add,← pow_mul]
        congr 1
        ring
      · simp [masked,hx]
  rw [sum_congr rfl h,sum_add_distrib,moment_sum hp i s,sum_const,
    card_roots hp,nsmul_eq_mul]
  have hs : (s.card:ℝ) ≤ n := by exact_mod_cast (show s.card ≤ n by simpa using card_le_univ s)
  nlinarith [sq_nonneg ((n:ℝ)-s.card)]

theorem sum_extra (hp : (n+1).Prime) :
    ∑ z ∈ primitiveRoots (n+1) ℂ, extraAt E z ≤ (n:ℝ) * (n*((n:ℝ)+1)) := by
  unfold extraAt extra
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => one_column E hp i)).trans (by simp)

end BipartiteRank.Fourier
