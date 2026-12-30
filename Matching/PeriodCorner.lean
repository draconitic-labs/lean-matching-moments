module

public import Matching.PeriodBounds
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# A complete final block
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Period

open Matrix Polynomial Fourier
variable {p k a : ℕ}

theorem prod_primitive (hp : p.Prime) :
    (∏ z ∈ primitiveRoots p ℂ, ‖1-z‖) = p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let u := Complex.exp (2 * Real.pi * Complex.I / (p:ℂ))
  have hu : IsPrimitiveRoot u p := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  have h := eval_one_cyclotomic_prime (p:=p) (R:=ℂ)
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hu,eval_prod] at h
  simp only [eval_sub,eval_X,eval_C] at h
  rw [←norm_prod,h,Complex.norm_natCast]

theorem prod_diff (hp : p.Prime) {u v : ℕ} (hu : u < v) (hv : v < p) :
    (∏ z ∈ primitiveRoots p ℂ, ‖z^v-z^u‖) = p := by
  let r := v-u
  have co : Nat.Coprime r p :=
    (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (show 0 < r by unfold r; omega) (by unfold r;omega))).symm
  obtain ⟨m,_,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime co hp.one_lt
  let s := primitiveRoots p ℂ
  have back (z : ℂ) (hz : z ∈ s) : (z^r)^m = z := by
    have h := (mem_primitiveRoots hp.pos).mp hz
    rw [←pow_mul,←pow_mod_orderOf,←h.eq_orderOf,hm,pow_one]
  have inj : Set.InjOn (fun z : ℂ => z^r) s := by
    intro x hx y hy e
    exact (back x hx).symm.trans ((congrArg (fun w : ℂ => w^m) e).trans (back y hy))
  have he : s.image (fun z => z^r) = s := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_iff.mpr inj])
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact (mem_primitiveRoots hp.pos).mpr
      ((((mem_primitiveRoots hp.pos).mp hw).pow_iff_coprime hp.pos _).mpr co)
  calc
    _ = ∏ z ∈ s, ‖1-z^r‖ := by
      apply prod_congr rfl
      intro z hz
      have h := ((mem_primitiveRoots hp.pos).mp hz).norm'_eq_one hp.ne_zero
      have e : z^v-z^u = (z^r-1)*z^u := by
        rw [sub_mul,one_mul,←pow_add,show r+u=v by unfold r;omega]
      rw [e,norm_mul,norm_pow,h,one_pow,mul_one,norm_sub_rev]
    _ = ∏ z ∈ s.image (fun z => z^r), ‖1-z‖ := by rw [prod_image inj]
    _ = _ := by rw [he];exact prod_primitive hp

theorem count_pairs (k : ℕ) :
    (∑ i : Fin k, (Ioi i).card) = k.choose 2 := by
  calc
    _ = ∑ i : Fin k, (Fin.revPerm i).val := by
      apply sum_congr rfl
      intro i _
      simp [Fin.revPerm,Fin.val_rev,Nat.sub_sub,Nat.add_comm]
    _ = ∑ i : Fin k, i.val := Equiv.sum_comp Fin.revPerm Fin.val
    _ = _ := by simpa only [←Fin.sum_univ_eq_sum_range,Nat.choose_two_right] using sum_range_id k

variable (B : ℕ → ℕ → Prop) [DecidableRel B]

theorem block_full (h : ∀ i j : Fin k, B i.val j.val) (z : ℂ) :
    block B k z = vandermonde (fun i : Fin k => z^i.val) := by
  ext i j
  simp [block,h,vandermonde_apply,←pow_mul,Nat.mul_comm]

theorem mass_full (hp : p.Prime) (hk : k ≤ p) (h : ∀ i j : Fin k, B i.val j.val) :
    mass p (fun z => (block B k z).det) = (p:ℝ)^(k.choose 2*2) := by
  unfold mass
  simp only [block_full B h,det_vandermonde,norm_prod]
  rw [prod_pow,pow_mul]
  congr 1
  rw [prod_comm,←count_pairs,←prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro i _
  rw [prod_comm,←prod_const]
  apply prod_congr rfl
  intro j hj
  exact prod_diff hp (show i < j from mem_Ioi.mp hj) (j.isLt.trans_le hk)

theorem full_ne (hk : k ≤ p) (h : ∀ i j : Fin k, B i.val j.val)
    {v : ℂ} (hv : IsPrimitiveRoot v p) : (block B k v).det ≠ 0 := by
  rw [block_full B h,det_vandermonde_ne_zero_iff]
  intro i j he
  exact Fin.ext (hv.pow_inj (i.isLt.trans_le hk) (j.isLt.trans_le hk) he)

end BipartiteRank.Period
