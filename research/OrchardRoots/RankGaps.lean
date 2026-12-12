import Focal

/-!
# Equal backward offsets preserve the identities of all seven lines
-/

namespace OrchardRoots.History
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep

variable {S : Finset ℝ²} {T U D : Finset Line} {p : ℝ²} {L M : Line} {h : ℝ}
variable {v : Line → ℝ} {m k r R C B : ℕ}
variable {y x z : Line → ℝ²} {E : Finset (ℝ² × ℝ²)}

variable {f : Fin 7 → Line → Line}

def offset (v : Line → ℝ) (T : Finset Line) (y : Line → ℝ²)
    (f : Fin 7 → Line → Line) (m : ℕ) (a : Line) (i : Fin 7) : Fin (m+1) :=
  ⟨min (position T v (y a) (v a) - position T v (y a) (v (f i a))) m,by omega⟩

lemma PointsTo.read (g : PointsTo T D v m E y x z f) (l : L ∈ D) (i : Fin 7) :
    f i L ∈ T ∧ y (f i L) = y L ∧
    (offset v T y f m L i).val + position T v (y L) (v (f i L)) = position T v (y L) (v L) := by
  by_cases k : i = 0
  · simp only [offset,k,show f 0 L = L from (g.ref _ l).1]
    simp [g.sub l]
  obtain ⟨a,e,_⟩ := (g.ref L l).2.2 i k
  obtain ⟨d,onL,less,b⟩ := mem_filter.mp a
  have m' := position_lt d onL less
  refine ⟨d,e,?_⟩
  change min (_ - _) _ + _ = _
  rw [min_eq_left (Nat.sub_le_iff_le_add.mpr (by rw [add_comm];exact b.le)),Nat.sub_add_cancel m'.le]

lemma PointsTo.bundle (g : PointsTo T D v m E y x z f) (a : Trio S T y x z)
    (o : Ordered S T h v) (u : U ⊆ D)
    (same : ∀ l ∈ U, ∀ q ∈ U, offset v T y f m l = offset v T y f m q) : Bundle T U y f := by
  refine ⟨fun i _ l => (g.read (u l) i).1,fun _ l i => (g.read (u l) i).2.1,
    fun _ l => (g.ref _ (u l)).2.1,?_⟩
  intro i L l M k eq
  have e := congrArg Fin.val (congrFun (same _ l _ k) i)
  obtain ⟨_,p,b⟩ := g.read (u l) i
  obtain ⟨_,q,c⟩ := g.read (u k) i
  have py := p.symm.trans ((congrArg y eq).trans q)
  have ll := g.sub (u l)
  have mm := g.sub (u k)
  have t : position T v (y M) (v L) = position T v (y M) (v M) := by
    rw [py,eq,e] at b
    exact b.symm.trans c
  exact position_inj o a.sub (a.pivot _ mm).1 ll (py ▸ (a.pivot _ ll).2) mm (a.pivot _ mm).2 t

theorem few_foci (C B m : ℕ) (cp : 0 < C) :
    ∃ N : ℕ, ∀ {S : Finset ℝ²} {T : Finset Line} {y x z : Line → ℝ²}
      {E : Finset (ℝ² × ℝ²)} {v : Line → ℝ} {h : ℝ},
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → Trio S T y x z → Ordered S T h v →
      E.card ≤ B*S.card → C*(foci T v m E y x z).card ≤ S.card^2 := by
  let J := Fin 7 → Fin (m+1)
  let K : ℕ := Fintype.card J
  have kp : 0 < K := Fintype.card_pos
  obtain ⟨N,bound⟩ := few_bundles (K*C) (B+1) (by positivity) (by omega)
  refine ⟨N,?_⟩
  intro S T y x z E v h n cap a o b
  let D := foci T v m E y x z
  have ref (L) (l : L ∈ D) := (mem_filter.mp l).2
  choose! t pick using ref
  let f (i) (l) := t l i
  have g : PointsTo T D v m E y x z f := ⟨filter_subset ..,pick⟩
  let d : Line → J := offset v T y f m
  have small (j) (_ : j ∈ (univ : Finset J)) :
      K*C*(D.filter fun l => d l = j).card ≤ S.card^2 :=
    (bound n cap a (g.bundle a o (filter_subset ..) (fun _ l _ k =>
      (mem_filter.mp l).2.trans (mem_filter.mp k).2.symm))
      ((g.thin a.first b).restrict (filter_subset ..))
      ((g.flip.thin a.last b).restrict (filter_subset ..))).le
  have q := sum_le_sum small
  have onD : Set.MapsTo d (↑D) (↑(univ : Finset J)) := fun _ _ => mem_univ _
  rw [←mul_sum,←card_eq_sum_card_fiberwise onD,sum_const,smul_eq_mul,card_univ,mul_assoc] at q
  exact Nat.le_of_mul_le_mul_left q kp

end
end OrchardRoots.History

#print axioms OrchardRoots.History.few_foci
