import E889HomogeneousDual

/-! A table of homogeneous logarithm witnesses excludes a least missing
prime as soon as the forced modulus exceeds its global exponent bound. -/
namespace Erdos889.HomogeneousDual
open Finset LogBook OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2
set_option exponentiation.threshold 700000

def coverage (p : ℕ) (gs : Array Group) (ids : Array ℕ) : Bool :=
  (List.range p).all fun k => k==0 ||
    match ids[k]? with
    | none => false
    | some j =>
      match gs[j]? with
      | none => false
      | some g => decide (insert p k.primeFactors ⊆ g.bases.toFinset)

theorem force {book : Book} (trusted : Trusted book) {p n u bound : ℕ}
    (big : 330<n) (sol : v_l 1 n=1) (pp : p.Prime) (small : p≤690000)
    (base : 2^u≤p) (cut : 650917<u*(bound+1)) (prior : ∀ q : ℕ, q.Prime → q<p → q∣n)
    {gs : Array Group} {ids : Array ℕ} (good : ∀ g∈gs, valid book p bound g=true)
    (cover : coverage p gs ids=true) : p∣n := by
  by_contra miss
  let k := p-n%p
  have rem := Nat.mod_lt n pp.pos
  have nz : n%p≠0 := fun h => miss (Nat.dvd_of_mod_eq_zero h)
  have pos : 0<k := by dsimp [k]; omega
  have lt : k<p := by dsimp [k]; omega
  have hit : p∣n+k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mod_eq_of_lt lt,show n%p+k=p by dsimp [k]; omega,Nat.mod_self]
  have sx : (n+k).primeFactors ⊆ insert p k.primeFactors := by
    rw [SecondMissing.recursive_support sol pp pos lt hit]
    apply Finset.insert_subset_insert
    intro q hq
    obtain ⟨le,pq⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
    exact pq.mem_primeFactors ((Nat.dvd_add_iff_right (prior q pq (le.trans_lt lt))).mpr
      (mem_filter.mp hq).2) pos.ne'
  have item := List.all_eq_true.mp cover k (List.mem_range.mpr lt)
  simp only [beq_iff_eq, Bool.or_eq_true,show ¬k=0 from pos.ne',false_or] at item
  split at item
  · contradiction
  · split at item
    · contradiction
    next g eq =>
      have sub := of_decide_eq_true item
      have ok := good g (Array.mem_of_getElem? eq)
      have lb := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1
      have dv := divisor trusted g ok pos lt (sx.trans sub) ((Finset.subset_insert ..).trans sub) prior
      have nx := Nat.add_pos_right n pos
      have le := Nat.le_of_dvd (pp.factorization_pos_of_dvd nx.ne' hit) dv
      have cap := (Multiples.further_solutions_40 big sol).2.1
      have ksmall : k<2^650917 := (lt.trans_le small).trans_le ((by decide : 690000≤2^20).trans
        (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 20≤650917)))
      have sz : n+k < 2^(650917+1) := by
        rw [pow_succ,Nat.mul_two]
        exact Nat.add_lt_add cap ksmall
      have exp : u*((n+k).factorization p) < 650917+1 := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
        rw [pow_mul]
        exact ((Nat.pow_le_pow_left base _).trans (Nat.le_of_dvd nx (Nat.ordProj_dvd ..))).trans_lt sz
      exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ exp))
        (cut.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (lb.trans_le le))))

end Erdos889.HomogeneousDual
#print axioms Erdos889.HomogeneousDual.force
