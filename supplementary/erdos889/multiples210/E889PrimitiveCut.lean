import E889PrimitiveIndex
import E889ResidueBranches

/-! Two distinct primitive orders at the same neighboring offset rule out
a solution whenever their progressions contain no eligible small prime. -/
namespace Erdos889.PrimitiveIndex
open OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2

def check (D R d M m : ℕ) : Bool := decide
  (2 < m ∧ m ≤ 900 ∧ 4 ∣ m ∧ m/2 ∣ M ∧ (M/(m/2))%2=1 ∧
    (∀ p : Fin (m+1), p.val.Prime → p.val∣m → p.val=2 ∨ p.val=3 ∨ p.val=5 ∨
      p.val=7 ∨ p.val=11 ∨ p.val=13) ∧
    (∀ p : Fin (2*d+1), p.val.Prime → m∣p.val-1 → (p.val∣D → p.val∣R+2*d) → False))

private theorem certified (p : ℕ) (h : p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13) : validPrime p = true := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem new_at {D R n d M m z : ℕ} (res : Nat.ModEq D n R) (large : 31≤z)
    (shape : n+d=d*z^M) (ok : check D R d M m = true) :
    ∃ p : ℕ, p.Prime ∧ 2*d<p ∧ p∣n+2*d ∧ orderOf (z : ZMod p)=m := by
  obtain ⟨lo,hi,four,div,odd,primes,old⟩ := of_decide_eq_true ok
  have bound : m≤(z-1)^m.totient := by
    have pos := Nat.totient_pos.mpr (by omega : 0 < m)
    obtain ⟨t,ht⟩ := Nat.totient_even lo
    calc
      m ≤ 900 := hi
      _ = 30^2 := by decide
      _ ≤ (z-1)^2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (z-1)^m.totient := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨p,pp,hit,order⟩ := primitive four (by omega) (by omega) bound (by
    intro q pq dq ne
    have ql := Nat.le_of_dvd (by omega : 0 < m) dq
    exact certified q ((primes ⟨q,by omega⟩ pq dq).resolve_left ne))
  let _ : Fact p.Prime := ⟨pp⟩
  have nz : (z:ZMod p)≠0 := by intro hz; simp [hz] at order; omega
  have prog : m∣p-1 := order ▸ ZMod.orderOf_dvd_card_sub_one nz
  have eq : m/2*2=m := by omega
  have pair := hit.trans (eq ▸ value_dvd_geometric (p:=2) (by decide) (by omega) (by omega))
  have gg : geometric 2 (z^(m/2))=z^(m/2)+1 := by simp [geometric,Finset.sum_range_succ,add_comm]
  rw [gg] at pair
  have odd' := Nat.odd_iff.mpr odd
  have lifts := odd'.nat_add_dvd_pow_add_pow (z^(m/2)) 1
  simp only [one_pow,←pow_mul,Nat.mul_div_cancel' div] at lifts
  have product : n+2*d=d*(z^M+1) := by rw [Nat.mul_add,Nat.mul_one,←shape]; omega
  have whole : p∣n+2*d := product ▸ dvd_mul_of_dvd_right (pair.trans lifts) d
  refine ⟨p,pp,?_,whole,order⟩
  by_contra! small
  exact old ⟨p,by omega⟩ pp prog (fun cover => Nat.modEq_zero_iff_dvd.mp
    (((res.of_dvd cover).add_right (2*d)).symm.trans (Nat.modEq_zero_iff_dvd.mpr whole)))

theorem obstruct {D R n d M m₁ m₂ z : ℕ} (res : Nat.ModEq D n R) (dp : 0<d)
    (large : 31≤z) (shape : n+d=d*z^M) (sol : v_l 1 n=1) (distinct : m₁≠m₂)
    (left : check D R d M m₁=true) (right : check D R d M m₂=true) : False := by
  obtain ⟨p,pp,lp,hp,ep⟩ := new_at res large shape left
  obtain ⟨q,pq,lq,hq,eq⟩ := new_at res large shape right
  have ne : p≠q := by rintro rfl; exact distinct (ep.symm.trans eq)
  exact two_primes (by omega) pp pq ne lp lq hp hq sol

theorem obstruct_at_hit {D R n d M m₁ m₂ q z : ℕ} (res : Nat.ModEq D n R) (dp : 0<d)
    (pq : q.Prime) (fresh : d<q) (size : 31≤q) (cover : q∣D) (hit : q∣R+d)
    (mp : 0<M) (shape : n+d=d*z^M) (sol : v_l 1 n=1) (distinct : m₁≠m₂)
    (left : check D R d M m₁=true) (right : check D R d M m₂=true) : False := by
  have qn := Nat.modEq_zero_iff_dvd.mp (((res.of_dvd cover).add_right d).trans (Nat.modEq_zero_iff_dvd.mpr hit))
  rw [shape] at qn
  have qz := pq.dvd_of_dvd_pow ((pq.dvd_mul.mp qn).resolve_left (fun hd => fresh.not_ge (Nat.le_of_dvd dp hd)))
  have zp : z≠0 := by rintro rfl; simp [zero_pow mp.ne'] at shape; omega
  exact obstruct res dp (size.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero zp) qz)) shape sol distinct left right

end Erdos889.PrimitiveIndex
#print axioms Erdos889.PrimitiveIndex.obstruct
