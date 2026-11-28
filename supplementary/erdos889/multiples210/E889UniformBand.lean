import E889UniformRank

/-! Check the common support partition once across a band. Each prime
supplies only a template index and its normalizing multiplier per support. -/
namespace Erdos889.UniformRank
open Finset LogBook HomogeneousDual

structure Pool where
  least : ℕ
  bases : List ℕ
  templates : Array Group

def poolOK (book : Book) (lo bound : ℕ) (pool : Pool) :=
  pool.templates.all fun t => (t.bases==pool.bases) && static book lo bound t

def offsetOK (hi : ℕ) (pools : Array Pool) (ids : Array ℕ) :=
  (List.range hi).all fun k => k==0 ||
    match ids[k]? with
    | none => false
    | some i =>
      match pools[i]? with
      | none => false
      | some pool => decide (pool.least≤k ∧ k.primeFactors ⊆ pool.bases.toFinset)

def selectOK (book : Book) (p : ℕ) (pools : Array Pool) (sel : Array (ℕ × ℕ)) :=
  (List.range pools.size).all fun i =>
    match pools[i]? with
    | none => false
    | some pool => decide (p≤pool.least) ||
      match sel[i]? with
      | none => false
      | some item =>
        match pool.templates[item.1]? with
        | none => false
        | some t => decide (0 < item.2 ∧ Nat.ModEq t.modulus (item.2*coeff book t p) 1)

theorem force {book : Book} (trusted : Trusted book) {lo hi p n bound u : ℕ}
    (big : 330<n) (sol : v_l 1 n=1) (prime : p.Prime) (low : lo≤p) (high : p≤hi)
    (small : hi≤690000) (base : 2^u≤lo) (cut : 650917<u*(bound+1))
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n)
    {pools : Array Pool} {ids : Array ℕ} {sel : Array (ℕ × ℕ)}
    (structural : ∀pool∈pools, poolOK book lo bound pool=true)
    (coverage : offsetOK hi pools ids=true) (rank : selectOK book p pools sel=true) : p∣n := by
  by_contra miss
  let k := p-n%p
  have rem := Nat.mod_lt n prime.pos
  have nz : n%p≠0 := fun h => miss (Nat.dvd_of_mod_eq_zero h)
  have pos : 0<k := by dsimp [k]; omega
  have lt : k<p := by dsimp [k]; omega
  have nx := Nat.add_pos_right n pos
  have hit : p∣n+k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mod_eq_of_lt lt,show n%p+k=p by dsimp [k]; omega,Nat.mod_self]
  have off := List.all_eq_true.mp coverage k (List.mem_range.mpr (lt.trans_le high))
  simp only [beq_iff_eq,Bool.or_eq_true,pos.ne',false_or] at off
  split at off
  · contradiction
  next i eig =>
    split at off
    · contradiction
    next pool ep =>
      obtain ⟨smallest,sub⟩ := of_decide_eq_true off
      have ilt := (getElem?_eq_some_iff.mp ep).1
      have choice := List.all_eq_true.mp rank i (List.mem_range.mpr ilt)
      simp only [ep, Bool.or_eq_true,decide_eq_true_eq,not_le.mpr (smallest.trans_lt lt),false_or] at choice
      split at choice
      · contradiction
      next pair _ =>
        split at choice
        · contradiction
        next t et =>
          obtain ⟨hv,unit⟩ := of_decide_eq_true choice
          have st := Array.all_eq_true_iff_forall_mem.mp
            (structural pool (Array.mem_of_getElem? ep)) t (Array.mem_of_getElem? et)
          obtain ⟨bases,tchecked⟩ := Bool.and_eq_true_iff.mp st
          have eqb : t.bases=pool.bases := eq_of_beq bases
          have hvalid := valid_normalized tchecked prime low hv unit
          let g := normalized t p pair.2
          have ss : insert p k.primeFactors ⊆ g.bases.toFinset := by
            simpa [g,normalized,eqb] using Finset.insert_subset_insert (a:=p) sub
          have sx := RankOffset.support sol prime pos lt prior hit
          have dv := divisor trusted g hvalid pos lt (sx.trans ss) ((Finset.subset_insert ..).trans ss) prior
          have le := Nat.le_of_dvd (prime.factorization_pos_of_dvd nx.ne' hit) dv
          have lb := (of_decide_eq_true (Bool.and_eq_true_iff.mp hvalid).1).1
          exact (Nat.not_lt_of_ge (RankOffset.exponent_bound big sol (lt.le.trans (high.trans small))
            (base.trans low) cut pos)) (lb.trans_le le)

end Erdos889.UniformRank
#print axioms Erdos889.UniformRank.force
