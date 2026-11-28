import E889SmallOffsets

/-! Square roots at the first multiples of 31 with offsets 12, 18, and 24. -/
namespace Erdos889.NeighborSquare

structure Row where
  k : ℕ
  d : ℕ
  x : ℕ
  y : ℕ
  deriving DecidableEq

def rows : List Row := [⟨12,3,3,1⟩, ⟨18,2,2,1⟩, ⟨24,6,2,3⟩]

theorem periodic {x e q : ℕ} (cycle : Nat.ModEq q (x^e) 1) (a : ℕ) :
    Nat.ModEq q (x^(a%e)) (x^a) := by
  have h := ((cycle.pow (a/e)).mul_left (x^(a%e))).symm
  simpa only [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] using h

private def test (k a b c : ℕ) : Bool :=
  [5,7,11].all fun q =>
    let t := (q-1)/2
    decide (Nat.ModEq q ((2^t)^a*(3^t)^b*(31^t)^c) (k^t))

private theorem parity {n a b c k : ℕ} (div : 6469693230∣n)
    (eq : n+k=2^a*3^b*31^c) : test k (a%2) (b%2) (c%2) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  apply decide_eq_true
  have data : ∀ q ∈ ([5,7,11] : List ℕ),
      let t := (q-1)/2
      q∣6469693230 ∧ Nat.ModEq q ((2^t)^2) 1 ∧ Nat.ModEq q ((3^t)^2) 1 ∧
      Nat.ModEq q ((31^t)^2) 1 := by decide
  obtain ⟨dv,p2,p3,p31⟩ := data q hq
  have h := ((Nat.modEq_zero_iff_dvd.mpr (dv.trans div)).add_right k).pow ((q-1)/2)
  rw [zero_add,eq,mul_pow,mul_pow,pow_right_comm 2,pow_right_comm 3,pow_right_comm 31] at h
  exact (((periodic p2 a).mul (periodic p3 b)).mul (periodic p31 c)).trans h

theorem shape {r : Row} (mem : r ∈ rows) {n : ℕ} (big : 330<n) (sol : v_l 1 n=1)
    (hit : 31∣n+r.k) : ∃ z : ℕ, 0<z ∧ 31∣z ∧ n+r.k=r.d*z^2 := by
  have t : ∀ r ∈ rows, 0<r.k ∧ r.k<29 ∧ 6∣r.k ∧ 0<r.d ∧ r.d<31 ∧
      (∀ p : Fin 29, p.val.Prime → p.val∣r.k → p.val=2 ∨ p.val=3) ∧
      ∀ a b c : Fin 2, test r.k a b c = true → 2^a.val*3^b.val*31^c.val=r.d := by
    decide +kernel
  obtain ⟨kp,lt,dk,dp,dl,primes,tab⟩ := t r mem
  have div := (Multiples.further_solutions_40 big sol).2.2.1
  have div' := (by decide : 223092870∣6469693230).trans div
  obtain ⟨a,b,c,h,_,_,_⟩ := PrimeTwentyNine.supported_offset (x:=2) (y:=3)
    (by decide : Nat.Prime 31) (lt.trans (by decide : 29<31)) kp lt div' hit
    (dvd_add ((by decide : 6∣223092870).trans div') dk) (by decide) primes sol
  have val := tab ⟨a%2,Nat.mod_lt _ (by decide)⟩ ⟨b%2,Nat.mod_lt _ (by decide)⟩
    ⟨c%2,Nat.mod_lt _ (by decide)⟩ (parity div h)
  dsimp only at val
  let z := 2^(a/2)*3^(b/2)*31^(c/2)
  have group (x e : ℕ) : x^e=x^(e%2)*(x^(e/2))^2 := by
    rw [←pow_mul,←pow_add,show e%2+e/2*2=e by omega]
  have eq : n+r.k=r.d*z^2 := by
    rw [h,group 2 a,group 3 b,group 31 c,←val]
    dsimp only [z]
    ring
  refine ⟨z,by dsimp only [z]; positivity,?_,eq⟩
  rw [eq] at hit
  have prime : Nat.Prime 31 := by decide
  exact prime.dvd_of_dvd_pow ((prime.dvd_mul.mp hit).resolve_left
    (fun hd => (Nat.not_le_of_gt dl) (Nat.le_of_dvd dp hd)))

end Erdos889.NeighborSquare
#print axioms Erdos889.NeighborSquare.shape
