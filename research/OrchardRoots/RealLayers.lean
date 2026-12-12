import LayeredCapture
import MobileFour

/-!
# A uniform sparsity theorem for seven or more layers of actual four-point lines
-/

namespace OrchardRoots.Track
open Finset Motion MvPolynomial
open scoped Classical
noncomputable section

variable {I ι J : Type} {A : Finset P} {S T U : Finset I}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {i j l : ι}
  {K k D L n : ℕ}
open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry
open Sweep (four)
variable {u : Fin 3 → I → ι → P} {V : ι → Finset ℝ²} {lineOf : ι → I → Sweep.Line}

structure Physical (S : Finset I) (u : Fin 3 → I → ι → P)
    (V : ι → Finset ℝ²) (lineOf : ι → I → Sweep.Line) (n : ℕ) : Prop where
  size : ∀ i, (V i).card = n
  cap : ∀ i, NonCollinearFor 5 (V i : Set ℝ²)
  ids : ∀ i, Set.InjOn (lineOf i) (↑S)
  rich : ∀ i, ∀ a ∈ S, lineOf i a ∈ four (V i)
  mem : ∀ i, ∀ a ∈ S, ∀ b, chart.symm (u b a i) ∈ V i ∧ chart.symm (u b a i) ∈ lineOf i a

lemma Layered.distinct (o : Layered A S u y) {a b : Fin 3} (ab : a ≠ b)
    {t : I} (ht : t ∈ S) [Fintype ι] (m : 7 ≤ Fintype.card ι) (i : ι) :
    u a t i ≠ u b t i := by
  obtain ⟨j,_,e,_⟩ := two_others m i
  obtain ⟨s,h⟩ := (o a b ab).1
  exact (h.cell _ ht).separated e

lemma marks_hit [Fintype ι] (m : 7 ≤ Fintype.card ι)
    (o : Layered A S u y) (p : Physical S u V lineOf n)
    {a b : Fin 3} (ab : a ≠ b) (sub : T ⊆ S) {F : Curve}
    (v : ∀ t ∈ T, value F (u a t i) = 0 ∧ value F (u b t i) = 0) :
    ∀ L ∈ T.image (lineOf i), Secants.hits (V i) F L := by
  intro L hL
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hL
  have a0 := p.mem i t (sub ht) a
  have b0 := p.mem i t (sub ht) b
  change 1 < _
  apply one_lt_card.mpr
  refine ⟨chart.symm (u a t i),mem_filter.mpr ⟨a0.1,a0.2,?_⟩,
    chart.symm (u b t i),mem_filter.mpr ⟨b0.1,b0.2,?_⟩,
    chart.symm.injective.ne (o.distinct ab (sub ht) m i)⟩
  · rw [Local.back];exact (v t ht).1
  rw [Local.back];exact (v t ht).2

theorem sparse_layers (ι : Type) [Fintype ι] (m : 7 ≤ Fintype.card ι)
    (k d K : ℕ) (hk : 0 < k) (dp : 0 < d) (hp : 0 < K) :
    ∃ N : ℕ, ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {u : Fin 3 → I → ι → P} {y : I → P} {V : ι → Finset ℝ²} {lineOf : ι → I → Sweep.Line},
      N ≤ n → A.card ≤ d*n → Capped A k → Layered A S u y →
      Physical S u V lineOf n → K*S.card < n^2 := by
  obtain ⟨D,B,N,bp,get⟩ := layered_capture ι m k (d^2*K) hk (by positivity)
  have rb : 0 < (B:ℝ) := by exact_mod_cast bp
  obtain ⟨M,few⟩ := Secants.few_secants D (B:ℝ)⁻¹ (by positivity)
  refine ⟨max M N,?_⟩
  intro I n A S u y V lineOf big an cap o phy
  by_contra! mass
  have bn : N ≤ d*n := ((le_max_right ..).trans big).trans (Nat.le_mul_of_pos_left _ dp)
  have a : (d*n)^2 ≤ d^2*K*S.card := by
    rw [mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ mass
  obtain ⟨i,F,nz,deg,r,t,ne,T,ts,mt,v⟩ := get bn an cap o a
  have mn : M ≤ (V i).card := by rw [phy.size];omega
  have lt := (lt_inv_mul_iff₀ rb).mp (few _ mn (phy.cap i) F nz deg (T.image (lineOf i))
    (fun _ h => by obtain ⟨s,hs,rfl⟩ := mem_image.mp h;exact phy.rich i s (ts hs))
    (marks_hit m o phy ne ts v))
  rw [card_image_of_injOn ((phy.ids i).mono (coe_subset.mpr ts)),phy.size] at lt
  have dn : n^2 ≤ B*T.card := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ dp) _).trans mt
  exact lt.not_ge (by exact_mod_cast dn)

end
end OrchardRoots.Track

#print axioms OrchardRoots.Track.sparse_layers
