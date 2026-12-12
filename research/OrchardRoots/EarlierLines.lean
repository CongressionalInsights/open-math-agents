import FiniteMenus

/-!
# An earlier interval separated from the current line by a prescribed gap
-/

namespace OrchardRoots.Gap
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

open Window (Listed Uniform Reads Rectangle near rate)
open History (position position_mono position_inj position_lt)
variable {g d i f : ℕ} {F : Tests (Fin i)} {H Y Z : Finset ℝ²} {q : ℝ²}

def index (T : Finset Line) (v : Line → ℝ) (y : Line → ℝ²) (l : Line) :=
  position T v (y l) (v l)

def Earlier (T : Finset Line) (v : Line → ℝ) (y : Line → ℝ²)
    (m d : ℕ) (l j : Line) :=
  y j = y l ∧ index T v y j + d ≤ index T v y l ∧ index T v y l < index T v y j + m

def inputs (T A : Finset Line) (v : Line → ℝ) (y x : Line → ℝ²)
    (m d : ℕ) (l : Line) :=
  (A.filter (Earlier T v y m d l)).image x

lemma Earlier.weaken {m' d' : ℕ} (e : Earlier T v y m d l k) (a : m ≤ m') (b : d' ≤ d) :
    Earlier T v y m' d' l k := by
  obtain ⟨u,v,w⟩ := e
  exact ⟨u,by omega,by omega⟩

lemma Earlier.past (p : Trio S T y x z) (e : Earlier T v y m d l k)
    (hk : k ∈ T) (dp : 0 < d) : k ∈ past T v m (y l) l := by
  obtain ⟨eq,a,b⟩ := e
  unfold index at a b
  rw [eq] at a b
  refine mem_filter.mpr ⟨hk,eq ▸ (p.pivot _ hk).2,?_,b⟩
  by_contra! c
  have t := position_mono T v (y l) c
  omega

lemma inputs_size (p : Trio S T y x z) (o : Ordered S T h v) (a : A ⊆ T)
    (el : l ∈ T) (m : ℕ) (dp : 0 < d) :
    (inputs T A v y x m d l).card ≤ m := by
  refine card_image_le.trans ((card_le_card ?_).trans
    (History.past_size o p.sub (p.pivot _ el).1 l m))
  intro k ek
  obtain ⟨j,e⟩ := mem_filter.mp ek
  exact e.past p (a j) dp

lemma near_rank (e : k ∈ near T v g y l) :
    y k = y l ∧ index T v y k < index T v y l + g ∧
      index T v y l < index T v y k + g := by
  obtain ⟨_,eq,t⟩ := mem_filter.mp e
  refine ⟨eq,?_⟩
  unfold index
  rw [eq]
  rcases t with u|u
  · obtain ⟨e,p,w,b⟩ := mem_filter.mp u
    exact ⟨(position_lt e p w).trans_le (Nat.le_add_right ..),b⟩
  obtain ⟨e,p,w,b⟩ := mem_filter.mp u
  exact ⟨b,(position_lt e p w).trans_le (Nat.le_add_right ..)⟩

lemma Earlier.before_near {j : Line} (e : Earlier T v y m d l k)
    (n : j ∈ near T v g y k) (safe : g ≤ d) :
    Earlier T v y (m+g) (d-g) l j := by
  obtain ⟨a,b,c⟩ := e
  obtain ⟨u,w,f⟩ := near_rank n
  refine ⟨u.trans a,?_,by omega⟩
  omega

lemma Earlier.after_near {j : Line} (e : Earlier T v y m d k j)
    (n : k ∈ near T v g y l) (safe : g ≤ d) :
    Earlier T v y (m+g) (d-g) l j := by
  obtain ⟨a,b,c⟩ := e
  obtain ⟨u,w,f⟩ := near_rank n
  exact ⟨a.trans u,by omega,by omega⟩

end
end OrchardRoots.Gap

#print axioms OrchardRoots.Gap.inputs_size
#print axioms OrchardRoots.Gap.Earlier.before_near
#print axioms OrchardRoots.Gap.Earlier.after_near
