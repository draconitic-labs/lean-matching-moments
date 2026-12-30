module

public import Matching.PeriodGrid
public import Matching.PeriodSteps
import Mathlib.Tactic

/-!
# Two determinant factorizations for periodic masks
-/

@[expose] public section
noncomputable section
open Finset
namespace BipartiteRank.Period

variable {R : Type*} [CommRing R]

open Matrix
variable (B : ℕ → ℕ → Prop) [DecidableRel B]
variable {p n : ℕ}

abbrev tile (p n : ℕ) (i j : Fin n) := B (i.val%p) (j.val%p)

abbrev corner (n : ℕ) (i j : Fin n) := B i.val j.val

def raw (p n : ℕ) (z : R) : Matrix (Fin n) (Fin n) R :=
  .of fun j i => if tile B p n i j then z^(i.val*j.val) else 0

def core (p n : ℕ) (z : R) : Matrix (Fin n) (Fin n) R :=
  .of fun j i => if tile B p n i j then
    z^(i.val*(j.val%p)) * gauss (z^p) i.val (j.val/p) else 0

def lower (p n : ℕ) (z : R) : Matrix (Fin n) (Fin n) R :=
  .of fun j i => if tile B p n i j then
    z^((i.val%p)*(j.val%p)) * step p (i.val/p) (i.val%p) (j.val/p) else 0

theorem raw_eq (hp : 0 < p) (z : R) :
    raw B p n z = grid n p (z^p) (delta (z^p)) * core B p n z := by
  ext j i
  let f (s h : ℕ) := if B (i.val%p) s then z^(i.val*s) * gauss (z^p) i.val h else 0
  rw [Matrix.mul_apply]
  change (if B (i.val%p) (j.val%p) then z^(i.val*j.val) else 0) =
    ∑ u : Fin n, grid n p (z^p) (delta (z^p)) j u * f (u.val%p) (u.val/p)
  rw [grid_sum hp]
  by_cases h : B (i.val%p) (j.val%p)
  · have e : z^(i.val*j.val) = z^(i.val*(j.val%p)) * ((z^p)^i.val)^(j.val/p) := by
      rw [←pow_mul,←pow_mul,←pow_add,show i.val*(j.val%p)+p*(i.val*(j.val/p)) =
        i.val*(j.val%p + p*(j.val/p)) by ring,Nat.mod_add_div]
    simp only [f,ite_eq_left h,e]
    rw [geometric_expansion (z^p) i.val (j.val/p),Finset.mul_sum]
    apply sum_congr rfl
    intro u _
    ring
  · simp [f,h]

def divisor (p n : ℕ) (z : R) := ∏ i : Fin n, delta (z^p) (i.val/p)

theorem raw_det (hp : 0 < p) (z : R) :
    (raw B p n z).det = divisor p n z * (core B p n z).det := by
  rw [raw_eq B hp,det_mul,grid_det]
  rfl

theorem core_map {S : Type*} [CommRing S] (f : R →+* S) (z : R) :
    f (core B p n z).det = (core B p n (f z)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply,core,apply_ite f,map_gauss]

theorem core_eq (hp : 0 < p) {z : R} (hz : z^p = 1) :
    core B p n z = lower B p n z * (grid n p (1:R) (fun _ => 1))ᵀ := by
  ext j i
  let f (s h : ℕ) := if B s (j.val%p) then
    z^(s*(j.val%p)) * step p h s (j.val/p) else 0
  rw [Matrix.mul_apply]
  simp only [transpose_apply]
  rw [sum_congr rfl (fun _ _ => mul_comm _ _)]
  change (if B (i.val%p) (j.val%p) then z^(i.val*(j.val%p)) *
      gauss (z^p) i.val (j.val/p) else 0) =
    ∑ u : Fin n, grid n p (1:R) (fun _ => 1) i u * f (u.val%p) (u.val/p)
  rw [grid_sum hp]
  by_cases h : B (i.val%p) (j.val%p)
  · have a : z^i.val = z^(i.val%p) := by
      calc
        _ = z^(i.val%p+p*(i.val/p)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add,pow_mul,hz,one_pow,mul_one]
    have b : (i.val.choose (j.val/p) : R) =
        ∑ h ∈ range (i.val/p+1), ((i.val/p).choose h : R) * step p h (i.val%p) (j.val/p) := by
      rw [←strided_expansion,Nat.mod_add_div]
    simp only [f,ite_eq_left h,hz,gauss_one,mul_one,pow_mul,a,b,mul_sum]
    apply sum_congr rfl
    intro u _
    ring
  · simp [f,h]

theorem core_det (hp : 0 < p) {z : R} (hz : z^p = 1) :
    (core B p n z).det = (lower B p n z).det := by
  rw [core_eq B hp hz,det_mul,det_transpose,grid_det]
  simp

end BipartiteRank.Period
