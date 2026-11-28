import E889TreeVerifier
import Mathlib.NumberTheory.Primorial

/-! An explicit short list of prime bases can be verified by a gcd. All row
coefficients are static for a shared template except the right-hand side. -/
namespace Erdos889.FastLeaf
open Finset ResidueBranches TreeVerifier LogBook

def setup (book : Book) (l : Leaf) (bases : List ℕ) : Bool :=
  let s := bases.toFinset
  let N := l.scale*l.modulus
  decide (0<l.d ∧ l.d<l.fresh ∧ l.d≤690000 ∧ l.fresh.Prime ∧
      ∀ b∈s, b.Prime ∧ (b=l.fresh ∨ b≤l.d)) &&
  l.weights.all (fun i => decide (i.1<book.size ∧ i.1.Prime ∧
    N∣i.2*(i.1-1) ∧ ∀ b∈s, ¬i.1∣b)) &&
  (if l.base=0 then decide (∀ b∈s, Nat.ModEq N (lhs book l b) 0)
   else decide (0<l.scale ∧ l.base∈s ∧
     650918*1024 ≤ Nat.log 2 (l.base^1024)*(l.bound+1) ∧
     ∀ b∈s, Nat.ModEq N (lhs book l b) (if b=l.base then l.scale else 0)))

def runtime (book : Book) (D R hi : ℕ) (l : Leaf) (bases : List ℕ) : Bool :=
  let N := l.scale*l.modulus
  let t := lhs book l (R+l.d) % N
  decide (D≠0 ∧ l.d≤hi ∧ l.fresh∣D ∧ l.fresh∣R+l.d ∧
      D.gcd (R+l.d) = ∏ b∈bases.toFinset, b) &&
  l.weights.all (fun i => decide (i.1∣D ∧ ¬i.1∣R+l.d)) &&
  (if l.base=0 then decide (t≠0%N)
   else decide (l.scale*(t/l.scale)=t ∧
     (l.bound < (t/l.scale)%l.modulus ∨ ((t/l.scale)%l.modulus=0 ∧ l.bound<l.modulus))))

def ok (book : Book) (D R hi : ℕ) (l : Leaf) (bases : List ℕ) : Bool :=
  setup book l bases && runtime book D R hi l bases

private theorem support_eq {D R d fresh : ℕ} (s : Finset ℕ)
    (nz : D≠0) (prior : primorial d∣D) (pf : fresh.Prime)
    (fd : fresh∣D) (fr : fresh∣R+d) (g : D.gcd (R+d) = ∏ b∈s, b)
    (small : ∀ b∈s, b.Prime ∧ (b=fresh ∨ b≤d)) :
    support R d fresh = s := by
  have nzg : D.gcd (R+d) ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero nz)).ne'
  have eqs : (D.gcd (R+d)).primeFactors = s := by
    rw [g,Nat.primeFactors_prod (fun b hb => (small b hb).1)]
  ext b
  constructor
  · intro hb
    rw [← eqs]
    rcases mem_insert.mp hb with rfl | h
    · exact pf.mem_primeFactors (Nat.dvd_gcd fd fr) nzg
    · obtain ⟨mem,dv⟩ := mem_filter.mp h
      obtain ⟨le,pb⟩ := Nat.mem_primesLE.mp mem
      exact pb.mem_primeFactors (Nat.dvd_gcd ((pb.dvd_primorial_iff.mpr le).trans prior) dv) nzg
  · intro hb
    obtain ⟨pb, off⟩ := small b hb
    rcases off with rfl|le
    · exact mem_insert_self _ _
    · have bg := Nat.dvd_of_mem_primeFactors (eqs.symm ▸ hb)
      exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,pb⟩,
        bg.trans (Nat.gcd_dvd_right ..)⟩)

theorem implies_original {book : Book} {D R hi : ℕ} {l : Leaf} {bases : List ℕ}
    (prior : primorial hi∣D) (ready : setup book l bases = true)
    (here : runtime book D R hi l bases = true) : leafOK book D R l = true := by
  unfold setup at ready
  unfold runtime at here
  simp only [Bool.and_eq_true] at ready here
  obtain ⟨⟨st,rows⟩,cols⟩ := ready
  obtain ⟨⟨rt,dynamic⟩,target⟩ := here
  obtain ⟨pos,lt,size,pf,small⟩ := of_decide_eq_true st
  obtain ⟨nz,dh,fd,fr,g⟩ := of_decide_eq_true rt
  have prior' := (primorial_dvd_primorial dh).trans prior
  have eqs := support_eq bases.toFinset nz prior' pf fd fr g small
  unfold leafOK
  simp only [eqs,Bool.and_eq_true]
  refine ⟨⟨decide_eq_true ?_,List.all_eq_true.mpr ?_⟩,?_⟩
  · refine ⟨pos,lt,size,pf,fd,fr,?_⟩
    intro b hb
    obtain ⟨le,pb⟩ := Nat.mem_primesLE.mp hb
    exact (pb.dvd_primorial_iff.mpr le).trans prior'
  · intro i hi
    obtain ⟨b,p,n,unit⟩ := of_decide_eq_true (List.all_eq_true.mp rows _ hi)
    obtain ⟨dv,u⟩ := of_decide_eq_true (List.all_eq_true.mp dynamic _ hi)
    exact decide_eq_true ⟨b,p,dv,n,u,unit⟩
  · by_cases z : l.base=0
    · rw [if_pos z] at cols target ⊢
      exact decide_eq_true ⟨of_decide_eq_true cols,of_decide_eq_true target⟩
    · rw [if_neg z] at cols target ⊢
      obtain ⟨sc,b,B,eq⟩ := of_decide_eq_true cols
      exact decide_eq_true ⟨sc,b,B,eq,of_decide_eq_true target⟩

theorem sound {book : Book} (trusted : Trusted book) {D R hi : ℕ} {l : Leaf} {bases : List ℕ}
    (prior : primorial hi∣D) (pass : ok book D R hi l bases = true) : EmptyClass D R := by
  obtain ⟨ready,here⟩ := Bool.and_eq_true_iff.mp pass
  intro n big sol res
  exact leaf_sound trusted _ (implies_original prior ready here) big sol res

end Erdos889.FastLeaf
#print axioms Erdos889.FastLeaf.sound
