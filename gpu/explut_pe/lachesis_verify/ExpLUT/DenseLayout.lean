import ExpLUT.ReplayBridge

/-! Dense output fields in allocation coordinates. The arithmetic arguments
use the two supported limb profiles, with either BP length. The body of a
linked kernel still has to satisfy the raw access condition below. -/

namespace ExpLUT
open LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

namespace Dense

def trapBase (p : Layout) (s : Shape) := p.sample + 4*inputSize s + 48*32
def drawBase (p : Layout) (s : Shape) := p.sample + 4*inputSize s + offlineSize s
def keyAnchor (p : Layout) (s : Shape) := p.key + 48 + 18*matrix s

/-- Bases in the order used by peArrays. The branch buffer stores matrices
offline and rows online. The two fixed Step slots precede key.anchor even
when the program has only one step. -/
def destination (p : Layout) (s : Shape) (st : Stage) (op : Work) (k : Nat) : Nat :=
  let online := match st with | .dec => true | _ => false
  let branch := fun e => if online then p.online + (1+e)*row s else p.branches + e*matrix s
  match op with
  | .setup => p.pk
  | .switch t e => if online then p.online + 5*row s else gate p s t e
  | .digits .. => p.scratch
  | .mul .. => p.scratch + 3*s.limbs*row s
  | .product t e => if online then branch e else gate p s t e + matrix s
  | .helper _ e => branch e
  | .lut t => if online then p.online else output p s t
  | .enc => match k with
    | 0 => p.ct
    | 1 => p.ct + anchor s
    | j+2 => ctInit p s + j*row s
  | .companion => ctInit p s + 6*row s
  | .factor => match k with
    | 0 => trapBase p s
    | 1 => trapBase p s + 48*s.rows*(3*s.limbs)*16
    | _ => status p s
  | .keyGen => p.sample + 8*s.limbs + 128*s.limbs*(s.rows+3*s.limbs)
  | .sample => match k with
    | 0 => drawBase p s
    | 1 => status p s + 16
    | _ => keyAnchor p s
  | .dec => p.result
  | .decode => p.result + (4+k)*poly s
  | .autProbe .. => 0

def targets (p : Layout) (s : Shape) (st : Stage) (op : Work) (n : Nat) :=
  peArrays s (destination p s st op) n op

def world : Arena := ⟨0,B,by simp⟩

/-- A no-wrap bound on each array and the only cross-allocation condition.
The sampling scratch objects and key anchors can occur in either order. -/
def Room (p : Layout) (s : Shape) (st : Stage) (op : Work) (n : Nat) :=
  (∀ a ∈ targets p s st op n, a.limit ≤ B) ∧
  (op = .sample → status p s + 20 ≤ keyAnchor p s ∨
    keyAnchor p s + 4*anchor s ≤ drawBase p s)

private theorem allocated {xs : List PEArray}
    (room : ∀ a ∈ xs, a.limit ≤ B)
    (wide : ∀ a ∈ xs, a.width ≤ a.stride)
    (apart : xs.Pairwise fun a b => a.limit ≤ b.base ∨ b.limit ≤ a.base) :
    PEAllocation world xs := by
  refine ⟨fun a ha => ⟨Nat.zero_le _,by simpa [world] using room a ha,wide a ha⟩,?_⟩
  intro a ha b hb ne
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp ha with rfl|ha'
    · rcases List.mem_cons.mp hb with rfl|hb'
      · exact False.elim (ne rfl)
      · exact first b hb'
    rcases List.mem_cons.mp hb with rfl|hb'
    · exact (first a ha').symm
    exact ih (fun c hc => room c (List.mem_cons_of_mem _ hc))
      (fun c hc => wide c (List.mem_cons_of_mem _ hc)) rest ha' hb'

end Dense

open ExpLUT.Dense

/-- No inter-array separation premise is needed for the polynomial
families, factor, key generation, encryption or decoding. -/
theorem dense_allocated {p : Layout} {s : Shape} {st : Stage} {op : Work} {n : Nat}
    (profile : s.dense) (room : Room p s st op n) :
    PEAllocation world (targets p s st op n) := by
  apply Dense.allocated room.1
  · cases op <;> simp [targets,peArrays,denseArray,List.range_succ]
    rcases profile.1 with ⟨hl,hm⟩|⟨hl,hm⟩ <;> simp [hl,hm]
  · have split := room.2
    clear room profile
    cases op <;> simp [targets,peArrays,denseArray,PEArray.limit,List.range_succ,destination] at split ⊢
    case enc =>
      have eq : 2*(3*s.limbs)*(256*s.limbs) = row s := by unfold row poly; ring
      simp only [ctInit,anchor,poly,eq]
      repeat' apply And.intro
      all_goals omega
    case factor =>
      have eq : offlineSize s = 48*32 + 16*(48*s.rows*(3*s.limbs)) +
          16*(48*s.rows*s.rows) + 48 := by unfold offlineSize; ring
      simp only [status,trapBase,eq]
      repeat' apply And.intro
      all_goals omega
    case sample =>
      have eq : (256*s.limbs)*(s.rows+3*s.limbs) = anchor s := Nat.mul_comm _ _
      simp only [drawBase, status, drawSize, eq] at split ⊢
      repeat' apply And.intro
      all_goals omega
    case decode =>
      simp only [poly]
      omega

#print axioms dense_allocated
end ExpLUT
