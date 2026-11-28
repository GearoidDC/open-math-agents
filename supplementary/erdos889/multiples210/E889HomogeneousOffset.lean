import E889HomogeneousDual
import E889RankOffset

/-! Apply a full-order weighted character certificate to one offset or to
the complement of a separately verified list of exceptional offsets. -/
namespace Erdos889.HomogeneousOffset
open Finset LogBook HomogeneousDual

theorem excludes {book : Book} (trusted : Trusted book) {n p k u bound : ℕ}
    (big : 330<n) (sol : v_l 1 n=1) (prime : p.Prime) (small : k≤690000)
    (base : 2^u≤p) (cut : 650917<u*(bound+1)) (kp : 0<k) (lt : k<p)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) (g : Group) (ok : valid book p bound g=true)
    (sub : insert p k.primeFactors ⊆ g.bases.toFinset) : ¬p∣n+k := by
  intro hit
  have sx := RankOffset.support sol prime kp lt prior hit
  have dv := divisor trusted g ok kp lt (sx.trans sub) ((Finset.subset_insert ..).trans sub) prior
  have lb := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
  have le := Nat.le_of_dvd (prime.factorization_pos_of_dvd (Nat.add_pos_right n kp).ne' hit) dv
  exact (Nat.not_lt_of_ge (RankOffset.exponent_bound big sol small base cut kp)) (lb.trans_le le)

def covers (p : ℕ) (gs : Array Group) (ids : Array ℕ) (exceptions : List ℕ) :=
  (List.range p).all fun k => (k==0 || decide (k∈exceptions)) ||
    match ids[k]? with
    | none => false
    | some j =>
      match gs[j]? with
      | none => false
      | some g => decide (insert p k.primeFactors ⊆ g.bases.toFinset)

theorem force {book : Book} (trusted : Trusted book) {n p u bound : ℕ}
    (big : 330<n) (sol : v_l 1 n=1) (prime : p.Prime) (small : p≤690000)
    (base : 2^u≤p) (cut : 650917<u*(bound+1)) (prior : ∀ q : ℕ, q.Prime → q<p → q∣n)
    {gs : Array Group} {ids : Array ℕ} {exceptions : List ℕ}
    (good : ∀ g∈gs, valid book p bound g=true) (cover : covers p gs ids exceptions=true)
    (other : ∀ k∈exceptions, ¬p∣n+k) : p∣n := by
  by_contra miss
  let k := p-n%p
  have rem := Nat.mod_lt n prime.pos
  have nz : n%p≠0 := fun h => miss (Nat.dvd_of_mod_eq_zero h)
  have kp : 0<k := by dsimp [k]; omega
  have lt : k<p := by dsimp [k]; omega
  have hit : p∣n+k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mod_eq_of_lt lt,show n%p+k=p by dsimp [k]; omega,Nat.mod_self]
  by_cases exc : k∈exceptions
  · exact other k exc hit
  have mem := List.all_eq_true.mp cover k (List.mem_range.mpr lt)
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,kp.ne',exc,false_or] at mem
  split at mem
  · contradiction
  · split at mem
    · contradiction
    next g eq =>
      exact excludes trusted big sol prime (lt.le.trans small) base cut kp lt prior g
        (good g (Array.mem_of_getElem? eq)) (of_decide_eq_true mem) hit

end Erdos889.HomogeneousOffset
#print axioms Erdos889.HomogeneousOffset.force
