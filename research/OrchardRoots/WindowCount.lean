import ReadAcross

/-!
# One finite rule recovers opposite marks in short angular windows
-/

namespace OrchardRoots.Window
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

open Recover (Works length)
open Freeze (From contains degree touches)
open Shift (Tests)
open History (Ordered)
variable {r s b : ℕ} {D : Tests (Fin r)}

open Motion (atPt)

lemma few_listed (D : Tests (Fin r)) (Y Q : Finset ℝ²)
    (all : ∀ p ∈ Q, Listed D Y p) :
    Q.card ≤ (2*Y.card)^r * (Freeze.degree D)^2 := by
  let V := (Y ×ˢ (univ : Finset (Fin 2))).image (fun p => atPt (chart p.1) p.2)
  let B := Fintype.piFinset (fun _ : Fin r => V)
  let H (a : Fin r → ℝ) := Q.filter fun p => contains D a (chart p)
  have sub : Q ⊆ B.biUnion H := by
    intro p hp
    obtain ⟨a,z,m⟩ := all p hp
    refine mem_biUnion.mpr ⟨a,Fintype.mem_piFinset.mpr ?_,mem_filter.mpr ⟨hp,m⟩⟩
    intro j
    obtain ⟨q,s,b,t⟩ := z j
    exact mem_image.mpr ⟨(q,b),mem_product.mpr ⟨s,mem_univ _⟩,t.symm⟩
  have few (a) : (H a).card ≤ (Freeze.degree D)^2 := by
    rw [←card_image_of_injective _ chart.injective]
    apply Freeze.few_points D a
    intro p hp
    obtain ⟨u,z,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp z).2
  have k : V.card ≤ 2*Y.card := card_image_le.trans_eq (by
    rw [card_product,card_univ,Fintype.card_fin,mul_comm])
  have c : B.card ≤ (2*Y.card)^r := by
    rw [show B = Fintype.piFinset (fun _ : Fin r => V) by rfl,Fintype.card_piFinset,
      prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left k _
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum (fun a _ => few a)).trans
    (by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ c)))

def Possible (T A : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²)
    (D : Tests (Fin r)) (m : ℕ) (l : Line) :=
  Listed D ((A ∩ near T v m y l).image x)

lemma window_count (p : Trio S T y x z) (o : Ordered S T h v) (e : l ∈ T) (m : ℕ)
    (D : Tests (Fin r)) (Q : Finset ℝ²)
    (all : ∀ q ∈ Q, Possible T A v y x D m l q) :
    Q.card ≤ (4*m)^r * (Freeze.degree D)^2 := by
  have small : ((A ∩ near T v m y l).image x).card ≤ 2*m :=
    card_image_le.trans ((card_le_card inter_subset_right).trans (near_size p o e m))
  exact (few_listed D _ Q all).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))

lemma Reads.larger (e : Reads T A v y x z D m b l) (sub : A ⊆ U) :
    Reads T U v y x z D m b l := by
  intro W size
  apply (e W size).mono
  intro p hp
  obtain ⟨a,t⟩ := mem_sdiff.mp hp
  exact mem_sdiff.mpr ⟨image_mono x (inter_subset_inter sub Subset.rfl) a,t⟩

lemma Reads.possible (e : Reads T A v y x z D m b l) (en : b ≤ m) :
    Possible T A v y x D m l (z l) := by
  have k := e ∅ (by simpa using en)
  simpa only [Possible,sdiff_empty] using k

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.window_count
