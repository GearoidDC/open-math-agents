import E889BandedCap
import E889SecondMissing

/-! A finite set of projective comparisons excludes every offset in a band. -/
namespace Erdos889.ProjectiveSieve
open Finset

/-- Use a fixed auxiliary prime when all factors of the offset are small. -/
theorem cover_offset {p k u B r₀ : ℕ} (kp : 0<k) (kl : k<p) (hi : p≤B)
    (room : B<(u+1)^2) (rprime : r₀.Prime) (rlo : u<r₀) (rhi : r₀<p) :
    ∃ r : ℕ, r.Prime ∧ u<r ∧ r<p ∧ k.primeFactors ⊆ insert r u.primesLE := by
  let large := k.primeFactors.filter (u < ·)
  have atmost : large.card≤1 := one_large_factor kp (kl.le.trans hi) room
  by_cases existsLarge : large.Nonempty
  · obtain ⟨r,hr⟩ := existsLarge
    obtain ⟨mem,gr⟩ := Finset.mem_filter.mp hr
    refine ⟨r,Nat.prime_of_mem_primeFactors mem,gr,(Nat.le_of_dvd kp (Nat.dvd_of_mem_primeFactors mem)).trans_lt kl,?_⟩
    intro q hq
    by_cases sm : q≤u
    · exact Finset.mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨sm,Nat.prime_of_mem_primeFactors hq⟩)
    · exact Finset.mem_insert.mpr (Or.inl ((Finset.card_le_one.mp atmost) q
        (Finset.mem_filter.mpr ⟨hq,by omega⟩) r hr))
  · refine ⟨r₀,rprime,rlo,rhi,?_⟩
    intro q hq
    have sm : q≤u := by
      by_contra! gt
      exact existsLarge ⟨q,Finset.mem_filter.mpr ⟨hq,gt⟩⟩
    exact Finset.mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨sm,Nat.prime_of_mem_primeFactors hq⟩)

/-- All numerical obligations refer only to primes in one bounded band. -/
structure Panel (ell u lo hi : ℕ) [Fact ell.Prime] where
  m : ℕ
  d : ℕ
  q : Fin m → ℕ
  inj : Function.Injective q
  c : Fin m → ℕ → ℕ
  t : Fin m → ℕ
  z : Fin m → ℕ
  T : (Fin m → ZMod ell) →ₗ[ZMod ell] (Fin d → ZMod ell)
  row_bounds : ∀ i, (q i).Prime ∧ u<q i ∧ q i≤lo
  order : ∀ i, (z i : ZMod (q i))^ell=1 ∧ (z i : ZMod (q i))≠1
  character : ∀ i b, b.Prime → b≤hi → b≠q i →
    (b : ZMod (q i))^(t i)=(z i : ZMod (q i))^(c i b)
  fixed : ∀ b ∈ u.primesLE, T (fun i => (c i b : ZMod ell))=0
  separates : ∀ p r : ℕ, p.Prime → lo<p → p≤hi → r.Prime → u<r → r<p →
    T (fun i => (c i p : ZMod ell))≠0 ∧
      key (T (fun i => (c i p : ZMod ell)))≠key (T (errorColumn q r)) ∧
      ∀ a : ZMod ell, key (T (fun i => (c i p : ZMod ell)))≠
        key (T (fun i => (c i r : ZMod ell)) + a • T (errorColumn q r))

theorem Panel.forces {ell u lo hi n p k r : ℕ} [Fact ell.Prime] (P : Panel ell u lo hi)
    (pp : p.Prime) (low : lo<p) (high : p≤hi) (rp : r.Prime) (rl : u<r) (rh : r<p)
    (kp : 0<k) (kl : k<p) (sx : (n+k).primeFactors=insert p k.primeFactors)
    (cover : k.primeFactors ⊆ insert r u.primesLE) (prior : ∀ q : ℕ, q.Prime → q<p → q∣n) :
    ell∣(n+k).factorization p := by
  obtain ⟨nz,err,lines⟩ := P.separates p r pp low high rp rl rh
  have support : (n+k).primeFactors ⊆ insert p (insert r u.primesLE) := by
    rw [sx]
    exact Finset.insert_subset_insert _ cover
  apply divides_exponent P.q P.inj u.primesLE (Ne.symm rh.ne)
    (fun h => (Nat.not_lt_of_ge (Nat.mem_primesLE.mp h).1) (rl.trans rh))
    (fun h => (Nat.not_lt_of_ge (Nat.mem_primesLE.mp h).1) rl) kp kl support
    (cover.trans (Finset.subset_insert ..)) P.c P.t P.z _ P.T P.fixed nz err lines
  intro i ne
  obtain ⟨prime,large,small⟩ := P.row_bounds i
  obtain ⟨ret,no⟩ := P.order i
  refine ⟨prior _ prime (small.trans_lt low),ret,no,?_⟩
  intro b hb
  rcases Finset.mem_insert.mp hb with eq|mem
  · subst b
    exact P.character i p pp high (small.trans_lt low).ne'
  rcases Finset.mem_insert.mp mem with eq|mem
  · subst b
    exact P.character i r rp (rh.le.trans high) ne.symm
  · obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp mem
    exact P.character i b pr (le.trans (rl.le.trans (rh.le.trans high))) (le.trans_lt large).ne

/-- Once a band's five panels are certified, every one of its first offsets
is eliminated using the same witnesses, including offsets with no large factor. -/
theorem close_band {u lo hi r₀ n p k : ℕ} (low : 6500≤lo) (top : hi≤690000)
    (room : hi<(u+1)^2) (rprime : r₀.Prime) (floorR : u<r₀) (ceilR : r₀≤lo)
    (big : 330<n) (sol : v_l 1 n=1) (pp : p.Prime) (pl : lo<p) (ph : p≤hi)
    (kp : 0<k) (kl : k<p) (hit : p∣n+k) (sx : (n+k).primeFactors=insert p k.primeFactors)
    (prior : ∀ q : ℕ, q.Prime → q<p → q∣n)
    (panels : ∀ ell ∈ ([5,7,11,13,17] : List ℕ), ∀ h : Fact ell.Prime,
      Nonempty (@Panel ell u lo hi h)) : False := by
  obtain ⟨r,rp,rl,rh,cover⟩ := cover_offset kp kl ph room rprime floorR (ceilR.trans_lt pl)
  apply band_obstruction big sol pp (low.trans_lt pl) (ph.trans top) kl hit
  intro ell mem
  have primes : ∀ e ∈ ([5,7,11,13,17] : List ℕ), e.Prime := by decide
  let _ : Fact ell.Prime := ⟨primes ell mem⟩
  obtain ⟨P⟩ := panels ell mem inferInstance
  exact P.forces pp pl ph rp rl rh kp kl sx cover prior

end Erdos889.ProjectiveSieve
#print axioms Erdos889.ProjectiveSieve.close_band
