import E889TriangularStep
import E889PreparedTables

/-! The first hit at offset 15 for a missing 79 leaves one exponent tuple. -/
namespace Erdos889.Triangular79
open Finset TriangularStep
set_option exponentiation.threshold 700000
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def s : Finset ℕ := {5,79,3}
private theorem expand (f : ℕ → ℕ) : (∑ b ∈ s, f b) = f 5+(f 79+f 3) := by
  simp [s,Finset.sum_insert]

private def w0 : List (ℕ × ℕ) := [(17,8085),(19,3080),(23,4200),(29,3960),(31,6160),(37,2310),(41,5313),(43,6600),(67,4200),(71,3960)]
private def c0 (v : ℕ) := if v=5 then 1 else 0
private theorem eq0 {x : ℕ} (pos : 0<x) (sup : x.primeFactors=s)
    (res : Nat.ModEq (primorial 78) x 15) : Nat.ModEq 9240
      (x.factorization 5) 1 := by
  have h := normalized (D:=primorial 78) (T:=15) (N:=9240) (t:=1) PreparedTables.trusted s w0 c0
    pos sup.le res (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [expand] at h
  norm_num [c0,add_assoc] at h ⊢
  exact h

private def w1 : List (ℕ × ℕ) := [(11,1008),(17,630),(19,420),(29,180),(37,945),(43,360),(61,756),(73,980)]
private def c1 (v : ℕ) := if v=5 then 689 else if v=79 then 1 else 0
private theorem eq1 {x : ℕ} (pos : 0<x) (sup : x.primeFactors=s)
    (res : Nat.ModEq (primorial 78) x 15) : Nat.ModEq 1260
      (689 * x.factorization 5 + x.factorization 79) 689 := by
  have h := normalized (D:=primorial 78) (T:=15) (N:=1260) (t:=689) PreparedTables.trusted s w1 c1
    pos sup.le res (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [expand] at h
  norm_num [c1,add_assoc] at h ⊢
  exact h

private def w2 : List (ℕ × ℕ) := [(11,384576192),(17,210315105),(19,53413360),(23,305912880),(29,206022960),(47,83603520),(53,221870880),(59,116035920)]
private def c2 (v : ℕ) := if v=5 then 261852853 else if v=79 then 299690407 else if v=3 then 1 else 0
private theorem eq2 {x : ℕ} (pos : 0<x) (sup : x.primeFactors=s)
    (res : Nat.ModEq (primorial 78) x 15) : Nat.ModEq 480720240
      (261852853 * x.factorization 5 + 299690407 * x.factorization 79 + x.factorization 3) 261852854 := by
  have h := normalized (D:=primorial 78) (T:=15) (N:=480720240) (t:=261852854) PreparedTables.trusted s w2 c2
    pos sup.le res (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [expand] at h
  norm_num [c2,add_assoc] at h ⊢
  exact h

private def first (i : ℕ) := 1+9240*i
private def second (i j : ℕ) := remainder 1260 (689*first i) 689 + 1260*j
private def third (i j : ℕ) := remainder 480720240 (261852853*first i+299690407*second i j) 261852854

private theorem possible : ∀ i : Fin 31, ∀ j : Fin 82,
    0<second i j → 0<third i j →
    2377*first i+6455*second i j+1623*third i j<666540032 →
    first i=46201 ∧ second i j=37380 ∧ third i j=90301 := by decide +kernel

theorem exclude {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (prior : ∀ q : ℕ, q.Prime → q<79 → q∣n) (hit : 79∣n+15) : False := by
  let x := n+15
  have xp : 0<x := by dsimp [x]; omega
  have div : primorial 78∣n := by
    have sub : (78 : ℕ).primesLE ⊆ n.primeFactors := by
      intro b hb
      obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hb
      exact Nat.mem_primeFactors.mpr ⟨pr,prior b pr (by omega),by omega⟩
    rw [primorial_eq_prod_primesLE]
    exact (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd n)
  have res : Nat.ModEq (primorial 78) x 15 := by simpa [x] using (Nat.modEq_zero_iff_dvd.mpr div).add_right 15
  have sup : x.primeFactors=s := by
    change (n+15).primeFactors=s
    rw [SecondMissing.recursive_support sol (by decide : Nat.Prime 79) (by decide : 0<15) (by decide : 15<79) hit]
    have equiv (b : ℕ) (hb : b∈(15 : ℕ).primesLE) : b∣n+15 ↔ b∣15 := by
      obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hb
      exact (Nat.dvd_add_iff_right (prior b pr (by omega))).symm
    rw [Finset.filter_congr equiv]
    decide +kernel
  let a := x.factorization 5
  let b := x.factorization 79
  let c := x.factorization 3
  have ep {v : ℕ} (hv : v∈s) : 0<x.factorization v := by
    have hv' : v∈x.primeFactors := sup.symm ▸ hv
    exact (Nat.prime_of_mem_primeFactors hv').factorization_pos_of_dvd xp.ne' (Nat.dvd_of_mem_primeFactors hv')
  have hb : 0<b := ep (by decide : 79∈s)
  have hc : 0<c := ep (by decide : 3∈s)
  have cap := (Multiples.further_solutions_40 big sol).2.1
  have size : x<2^(650917+1) := by
    rw [pow_succ,Nat.mul_two]
    exact Nat.add_lt_add cap ((by decide : 15<2^4).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 4≤650917)))
  have W := ExponentBudget.weighted xp (by decide : 0<1024) size
  rw [sup,expand] at W
  have budget : 2377*a+6455*b+1623*c<666540032 := by
    simpa only [a,b,c,add_assoc,show Nat.log 2 (5^1024)=2377 by decide +kernel,
      show Nat.log 2 (79^1024)=6455 by decide +kernel,show Nat.log 2 (3^1024)=1623 by decide +kernel] using W
  have e1 : a%9240=1 := eq0 xp sup res
  have e2 : b%1260=remainder 1260 (689*a) 689 := residue (by decide) (eq1 xp sup res)
  have e3 : c%480720240=remainder 480720240 (261852853*a+299690407*b) 261852854 :=
    residue (by decide) (eq2 xp sup res)
  let i : Fin 31 := ⟨a/9240,by clear * - budget; omega⟩
  let j : Fin 82 := ⟨b/1260,by clear * - budget; omega⟩
  have ha : first i=a := by
    change 1+9240*(a/9240)=a
    rw [←e1,Nat.mod_add_div]
  have hbb : second i j=b := by
    change remainder 1260 (689*first i) 689+1260*(b/1260)=b
    rw [ha,←e2,Nat.mod_add_div]
  have hcc : third i j=c := by
    rw [third,ha,hbb,←e3,Nat.mod_eq_of_lt (by clear * - budget; omega)]
  have only := possible i j
  rw [ha,hbb,hcc] at only
  obtain ⟨aa,bb,cc⟩ := only hb hc budget
  have fac := Nat.prod_factorization_pow_eq_self xp.ne'
  change (∏ v ∈ x.primeFactors, v^x.factorization v)=x at fac
  rw [sup] at fac
  have factors : 5^a*(79^b*3^c)=x := by simpa [s,Finset.prod_insert,a,b,c] using fac
  rw [aa,bb,cc] at factors
  have mod1 : 109∣n+46 := by
    change 109∣x+31
    rw [←factors]
    decide +kernel
  have mod2 : 151∣n+46 := by
    change 151∣x+31
    rw [←factors]
    decide +kernel
  exact OMA.R_Erdos889_erdos_889_variants_v1_eq_1_finite_R2.two_primes (by decide : 0<46)
    (by decide : Nat.Prime 109) (by decide : Nat.Prime 151) (by decide)
    (by decide) (by decide) mod1 mod2 sol

end Erdos889.Triangular79
#print axioms Erdos889.Triangular79.exclude
