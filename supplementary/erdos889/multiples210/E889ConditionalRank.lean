import E889HomogeneousOffset

/-! A first character combination restricts the missing prime's exponent to
multiples of a step. A second relation can then rule out each of its remaining
values using the exponent bound of an auxiliary prime. -/
namespace Erdos889.ConditionalRank
open Finset LogBook HomogeneousDual

def relationOK (book : Book) (p b a : ℕ) (g : Group) : Bool :=
  let s := g.bases.toFinset
  decide (0<g.modulus ∧ p∈s ∧ b∈s ∧
    ∀ z∈s, Nat.ModEq g.modulus (coeff book g z) ((if z=b then 1 else 0)+(if z=p then a else 0))) &&
  g.weights.all (fun i => decide (i.1<book.size ∧ i.1.Prime ∧ i.1<p ∧
    g.modulus∣i.2*(i.1-1) ∧ ∀ z∈s, ¬i.1∣z))

theorem relation {book : Book} (trusted : Trusted book) {p k n b a : ℕ} (g : Group)
    (ok : relationOK book p b a g=true) (kp : 0<k) (lt : k<p)
    (sx : (n+k).primeFactors ⊆ g.bases.toFinset) (sk : k.primeFactors ⊆ g.bases.toFinset)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) :
    Nat.ModEq g.modulus ((n+k).factorization b+a*(n+k).factorization p) (k.factorization b) := by
  obtain ⟨shape,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,pm,bm,unit⟩ := of_decide_eq_true shape
  let s := g.bases.toFinset
  let w := g.weights.toFinset
  have each (i : ℕ × ℕ) (hi : i∈w) :=
    of_decide_eq_true (List.all_eq_true.mp rows i (List.mem_toFinset.mp hi))
  have sums {x : ℕ} (pos : 0<x) (sub : x.primeFactors ⊆ s)
      (cong : ∀ q : ℕ, q.Prime → q<p → Nat.ModEq q x k) :
      Nat.ModEq g.modulus (x.factorization b+a*x.factorization p) (coeff book g k) := by
    have row (i : ℕ × ℕ) (hi : i∈w) :
        Nat.ModEq (i.1-1) (∑ z ∈ s, log book i.1 z * x.factorization z) (log book i.1 k) := by
      obtain ⟨size,prime,less,_,units⟩ := each i hi
      have ku : ¬i.1∣k := fun h => units _ (sk (prime.mem_primeFactors h kp.ne')) (dvd_refl _)
      obtain ⟨hm,ret,short,_⟩ := of_decide_eq_true (trusted i.1 size prime)
      apply AffineCharacter.row s (log book i.1) pos sub (cong _ prime less)
        (by omega : 0 < i.1-1) (z:=(entry book i.1).generator) (t:=1)
      · apply AffineCharacter.order_verified (by omega)
        · simpa only [Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr ret
        · intro d hd
          simpa only [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] using short d hd
      · simpa only [pow_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr
          (observed trusted size prime ku)
      · intro z hz
        simpa only [pow_one,Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff ..).mpr
          (observed trusted size prime (units z hz))
    have H := AffineCharacter.combine w s (fun i => log book i.1) x.factorization
      (fun i => log book i.1 k) (fun i => i.1-1) Prod.snd g.modulus row
      (fun i hi => (each i hi).2.2.2.1)
    have iso := Nat.ModEq.sum (s:=s) (fun z hz => (unit z hz).mul_right (x.factorization z))
    have two : Nat.ModEq g.modulus (∑ z∈s, coeff book g z*x.factorization z)
        (x.factorization b+a*x.factorization p) := by
      simpa [s,add_mul,Finset.sum_add_distrib,ite_mul,bm,pm] using iso
    exact two.symm.trans H
  have H := (sums (Nat.add_pos_right n kp) sx (fun q pq hq => by
    simpa using (Nat.modEq_zero_iff_dvd.mpr (prior q pq hq)).add_right k)).trans
    (sums kp sk (fun _ _ _ => Nat.ModEq.refl _)).symm
  simpa only [Nat.factorization_eq_zero_of_lt lt,Nat.mul_zero,Nat.add_zero] using H

def gaps (N a step origin upperP upperB : ℕ) :=
  (List.range (upperP/step+1)).all fun j =>
    j==0 || decide (upperB < (origin+(N-(a*(step*j))%N))%N)

private theorem gap_sound {N a step x e origin upperP upperB : ℕ}
    (nm : 0<N) (st : 0<step) (pos : 0<e) (dv : step∣e) (ep : e≤upperP) (xb : x≤upperB)
    (h : Nat.ModEq N (x+a*e) origin) (ok : gaps N a step origin upperP upperB=true) : False := by
  obtain ⟨j,rfl⟩ := dv
  have nz : j≠0 := by intro z; simp [z] at pos
  have le : j≤upperP/step := (Nat.le_div_iff_mul_le st).mpr (by
    rw [Nat.mul_comm j step]
    exact ep)
  have bad := List.all_eq_true.mp ok j (List.mem_range.mpr (Nat.lt_succ_of_le le))
  have gt : upperB < (origin+(N-(a*(step*j))%N))%N := by simpa [nz] using bad
  let v := a*(step*j)
  have vl := Nat.mod_lt v nm
  have zero : Nat.ModEq N (v+(N-v%N)) 0 := by
    apply ((Nat.mod_modEq v N).symm.add_right _).trans
    rw [Nat.add_sub_of_le vl.le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have eq : Nat.ModEq N x (origin+(N-v%N)) := by
    calc
      x ≡ x+(v+(N-v%N)) [MOD N] := by simpa using zero.symm.add_left x
      _ = (x+v)+(N-v%N) := (Nat.add_assoc ..).symm
      _ ≡ _ [MOD N] := h.add_right _
  change x%N=(origin+(N-v%N))%N at eq
  have gt' : upperB<x%N := by rw [eq]; exact gt
  exact (Nat.not_lt_of_ge ((Nat.mod_le x N).trans xb)) gt'

theorem excludes {book : Book} (trusted : Trusted book) {p k n b a u v upperP upperB : ℕ}
    (big : 330<n) (sol : v_l 1 n=1) (pp : p.Prime) (small : k≤690000)
    (pbase : 2^u≤p) (pcut : 650917<u*(upperP+1))
    (bbase : 2^v≤b) (bcut : 650917<v*(upperB+1)) (kp : 0<k) (lt : k<p)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) (first second : Group)
    (one : valid book p 0 first=true) (two : relationOK book p b a second=true)
    (s1 : insert p k.primeFactors ⊆ first.bases.toFinset)
    (s2 : insert p k.primeFactors ⊆ second.bases.toFinset)
    (no : gaps second.modulus a first.modulus (k.factorization b) upperP upperB=true) : ¬p∣n+k := by
  intro hit
  have sx := RankOffset.support sol pp kp lt prior hit
  have dv := divisor trusted first one kp lt (sx.trans s1) ((Finset.subset_insert ..).trans s1) prior
  have h := relation trusted second two kp lt (sx.trans s2) ((Finset.subset_insert ..).trans s2) prior
  have N := (of_decide_eq_true (Bool.and_eq_true_iff.mp two).1).1
  have st := (of_decide_eq_true (Bool.and_eq_true_iff.mp one).1).1
  exact gap_sound N st (pp.factorization_pos_of_dvd (Nat.add_pos_right n kp).ne' hit) dv
    (RankOffset.exponent_bound big sol small pbase pcut kp)
    (RankOffset.exponent_bound big sol small bbase bcut kp) h no

end Erdos889.ConditionalRank
#print axioms Erdos889.ConditionalRank.excludes
