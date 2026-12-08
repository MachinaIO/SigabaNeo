import PE.RingBTVW.LayerCipherLoaderCost
import PE.RingBTVW.LayerRowTrapdoor

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids

open SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Tape
open Tape.Prog Family

/-- Gather one matrix row per entry from a contiguous family on the witness
tape. The next field remains on the input tape after the last matrix. -/
def gatherRows (before width after : ℕ) : ℕ → Tape.Prog 2
  | 0 => nop 0
  | j+1 => (tailsP 0 before).seq ((appendP 1 0 width).seq
      ((tailsP 0 after).seq (gatherRows before width after j)))

theorem gatherRows_run {α : Type*} (l : List α) (left middle right : α → List Bool)
    (a b c : ℕ) (ha : ∀ i, (left i).length = a) (hb : ∀ i, (middle i).length = b)
    (hc : ∀ i, (right i).length = c) (tail acc : List Bool) :
    (gatherRows a b c l.length).run
      ![l.flatMap (fun i => left i ++ (middle i ++ right i)) ++ tail, acc] =
      ![tail,acc ++ l.flatMap middle] := by
  induction l generalizing acc with
  | nil => simp [gatherRows]
  | cons i is ih =>
    let rest := is.flatMap (fun i => left i ++ (middle i ++ right i)) ++ tail
    let input : Store 2 := ![left i ++ (middle i ++ (right i ++ rest)),acc]
    have run : (tailsP 0 c).run ((appendP 1 0 b).run ((tailsP 0 a).run input)) =
        ![rest,acc ++ middle i] := by
      funext j
      fin_cases j <;> simp [input,run_tailsP,run_appendP (by decide : (1 : Fin 2) ≠ 0),
        ← ha i,← hb i,← hc i]
    simp only [List.length_cons,gatherRows,run_seq,List.flatMap_cons,List.append_assoc]
    change (gatherRows a b c is.length).run ((tailsP 0 c).run
      ((appendP 1 0 b).run ((tailsP 0 a).run input))) = _
    rw [run,ih]
    simp [List.append_assoc]

theorem gatherRows_count (a b c j : ℕ) :
    (gatherRows a b c j).LoopFree ∧ (gatherRows a b c j).pcount = j*(a+2*b+c+3)+1 := by
  induction j with
  | zero => exact ⟨trivial,by simp [gatherRows,nop,pcount]⟩
  | succ j ih =>
    refine ⟨⟨(BggLoaderCost.tails_count ..).1,loopFree_appendP ..,(BggLoaderCost.tails_count ..).1,ih.1⟩,?_⟩
    simp only [gatherRows,pcount,(BggLoaderCost.tails_count ..).2,pcount_appendP,ih.2,Nat.succ_mul]
    ring

theorem gatherRows_cert (a b c : ℕ) : ∀ j, (gatherRows a b c j).WF ∧ (gatherRows a b c j).CoinFree
  | 0 => ⟨trivial,rfl⟩
  | j+1 => wf_coinFree_seq ⟨wf_tailsP ..,coinFree_tailsP ..⟩ (wf_coinFree_seq
      ⟨wf_appendP ..,coinFree_appendP ..⟩ (wf_coinFree_seq ⟨wf_tailsP ..,coinFree_tailsP ..⟩ (gatherRows_cert a b c j)))

theorem gatherMatrixRows {α} (entries : List α) {N K k d : ℕ}
    (A : α → Matrix (Fin d) (Fresh.Col k) (Rq N K)) (i : Fin d) (tail acc : List Bool) :
    let width := lenA N K k 1
    (gatherRows (i.val*width) width ((d-(i.val+1))*width) entries.length).run
      ![entries.flatMap (fun j => colsW N K k d (A j)) ++ tail, acc] =
      ![tail, acc ++ entries.flatMap (fun j => rowW N K k (Lattices.rowOf (A j) i))] := by
  intro width
  let rows := List.finRange d
  let word j r := rowW N K k (Lattices.rowOf (A j) r)
  have len j r : (word j r).length = width := length_matW ..
  let left j := (rows.take i.val).flatMap (word j)
  let right j := (rows.drop (i.val+1)).flatMap (word j)
  have split (j) : colsW N K k d (A j) = left j ++ (word j i ++ right j) := by
    rw [← pack_rows]
    have hi : i.val < rows.length := by simp [rows]
    have eq := List.take_append_drop i.val rows
    rw [List.drop_eq_getElem_cons hi] at eq
    have atIndex : rows[i.val] = i := by simp [rows]
    have words := congrArg (List.flatMap (word j)) eq
    simpa only [List.flatMap_append,List.flatMap_cons,atIndex,List.append_assoc] using words.symm
  simp only [split]
  apply gatherRows_run entries left (fun j => word j i) right
  · intro j
    change ((rows.take i.val).flatMap (word j)).length = _
    rw [RingBTVW.Prog.length_flatMap_const _ width _ (len j)]
    simp [rows]
  · exact fun j => len j i
  · intro j
    change ((rows.drop (i.val+1)).flatMap (word j)).length = _
    rw [RingBTVW.Prog.length_flatMap_const _ width _ (len j)]
    simp [rows]

/-- Uniform clock of the gather on any tape bounds, including the unconsumed
suffix and any output already accumulated. -/
theorem gatherRows_clock (a b c j M : ℕ) (l : Fin 2 → ℕ) (fit : ∀ i, l i ≤ M) :
    let count := j*(a+2*b+c+3)+1
    (gatherRows a b c j).timeBoundT l ≤ count*(2*(M+count)+5) := by
  have h := timeBoundT_le_pcount _ (gatherRows_count a b c j).1 l fit
  rwa [(gatherRows_count a b c j).2] at h

section Selected
open Fresh RingBTVW.Prog PE.BranchingProgram
variable (S t : ℕ)
local notation "n" => (t+1)
local notation "m" => (parameterIndex S n)
local notation "N" => (degree m)
local notation "K" => (modulusBits m)
local notation "k" => (digits m)
local notation "d" => (columns m)
local notation "idx" => (Input n × BI N k)
local notation "cfg" => (config m (predicateBound S n))

private noncomputable abbrev keyCodec := publicCodec n (digit_capacity m) cfg
private abbrev c0Codec := matEnc («N» := N) («K» := K) (Fin 1) (Fin d)
private noncomputable abbrev offset := fixLen (keyCodec S t) + 8*n + fixLen (c0Codec S t)

/-- Consume the fixed public key, attribute and base row, then take the requested
short row from every R and W matrix in their on-tape order. -/
noncomputable def selectedRowStreams (i : Fin d) : Tape.Prog 2 :=
  let width := lenA N K k 1
  let gather := gatherRows (i.val*width) width ((d-(i.val+1))*width)
  (tailsP 0 (offset S t)).seq ((gather (Enum.list (α := Input n)).length).seq
    (gather (Enum.list (α := idx)).length))

/-- Each matrix scan consumes all columns whichever row is selected. The extra copy
of one row in the count is the write to the output tape. -/
theorem selectedRowStreams_count (i : Fin d) :
    let w := lenA N K k 1
    (selectedRowStreams S t i).LoopFree ∧
    (selectedRowStreams S t i).pcount = offset S t + 3 +
      ((Enum.list (α := Input n)).length + (Enum.list (α := idx)).length)*((d+1)*w+3) := by
  intro w
  refine ⟨⟨(BggLoaderCost.tails_count ..).1,(gatherRows_count ..).1,(gatherRows_count ..).1⟩,?_⟩
  have sum : i.val + 2 + (d-(i.val+1)) = d+1 := by have := i.isLt; omega
  have scan : i.val*w + 2*w + (d-(i.val+1))*w = (d+1)*w := by
    rw [← Nat.add_mul,← Nat.add_mul,sum]
  simp only [selectedRowStreams,pcount,(BggLoaderCost.tails_count ..).2,(gatherRows_count ..).2]
  change _ + 1 + ((_*(i.val*w+2*w+(d-(i.val+1))*w+3)+1) +
    (_*(i.val*w+2*w+(d-(i.val+1))*w+3)+1)) = _
  rw [scan]
  ring

theorem selectedRowStreams_cert (i : Fin d) : (selectedRowStreams S t i).WF ∧ (selectedRowStreams S t i).CoinFree :=
  wf_coinFree_seq ⟨wf_tailsP ..,coinFree_tailsP ..⟩ (wf_coinFree_seq (gatherRows_cert ..) (gatherRows_cert ..))

theorem selectedRowStreams_run (i : Fin d) (v : KeyWitness S t) (pk ct) :
    let tail := (FixedEnc.fun (α := Input n) (matEnc («N» := N) («K» := K) (Fin 2) (Fresh.Col k))).enc v.Ψ ++
      (Encryption.ciphertextCodec (digit_capacity m) cfg n).enc ct
    let rowsR := (Enum.list (α := Input n)).flatMap (fun a => rowW N K k (Lattices.rowOf (v.Rm a) i))
    let rowsW := (Enum.list (α := idx)).flatMap (fun a => rowW N K k (Lattices.rowOf (v.W a) i))
    (selectedRowStreams S t i).run ![(selectedCodec S t).enc ((pk,ct),v),[]] =
      ![tail,rowsR ++ rowsW] := by
  intro tail rowsR rowsW
  let r := Enum.list (α := Input n)
  let w := Enum.list (α := idx)
  let rawR := r.flatMap (fun a => colsW N K k d (v.Rm a))
  let rawW := w.flatMap (fun a => colsW N K k d (v.W a))
  let p := (keyCodec S t).enc pk ++ Growing.encAttribute n v.attributeBits ++ (c0Codec S t).enc v.c₀
  have hp : p.length = offset S t := by
    simp only [p,List.length_append,Growing.attribute_length]
    rw [(keyCodec S t).length pk,(c0Codec S t).length v.c₀]
    rfl
  have encode {α : Type} [Enum α] (F : α → Matrix (Fin d) (Fresh.Col k) (Rq N K)) :
      (FixedEnc.fun (α := α) (matEnc («N» := N) («K» := K) (Fin d) (Fresh.Col k))).enc F =
        (Enum.list (α := α)).flatMap (fun a => colsW N K k d (F a)) := by
    change (Enum.list.map F).flatMap _ = _
    simp only [List.flatMap_map,matEnc_cols]
  have fields : (selectedCodec S t).enc ((pk,ct),v) = p ++ (rawR ++ (rawW ++ tail)) := by
    let matrix := matEnc («N» := N) («K» := K) (Fin d) (Fresh.Col k)
    let rword := (FixedEnc.fun (α := Input n) matrix).enc v.Rm
    let wword := (FixedEnc.fun (α := idx) matrix).enc v.W
    let psi := (FixedEnc.fun (α := Input n) (matEnc («N» := N) («K» := K) (Fin 2) (Fresh.Col k))).enc v.Ψ
    let ctword := (Encryption.ciphertextCodec (digit_capacity m) cfg n).enc ct
    change ((keyCodec S t).enc pk ++ (Growing.encAttribute n v.attributeBits ++
      ((c0Codec S t).enc v.c₀ ++ (rword ++ (wword ++ psi))))) ++ ctword = _
    rw [show rword = rawR from encode (α := Input n) v.Rm,show wword = rawW from encode (α := idx) v.W]
    simp only [p,tail,psi,ctword,List.append_assoc]
  have skip : (tailsP 0 (offset S t)).run ![(selectedCodec S t).enc ((pk,ct),v),[]] =
      ![rawR ++ (rawW ++ tail),[]] := by
    funext j
    fin_cases j <;> simp [run_tailsP,fields,← hp]
  rw [selectedRowStreams,run_seq,skip,run_seq,
    gatherMatrixRows r v.Rm i (rawW ++ tail) [],List.nil_append]
  exact gatherMatrixRows w v.W i tail rowsR

end Selected

open RingBTVW.Prog
attribute [local irreducible] PolyCost

/-- The same polynomial bounds hold for every requested row of the two families. -/
theorem selectedRowStreams_resources (S : ℕ) (hS : 0 < S) :
    ∃ P B, PolyCost P 23 ∧ PolyCost B 46 ∧ ∀ t (i : Fin (columns (parameterIndex S (t+1)))),
      let g := selectedRowStreams S t i
      g.LoopFree ∧ g.pcount ≤ P t ∧ g.timeBoundT ![fixLen (selectedCodec S t),0] ≤ B t := by
  let m t := parameterIndex S (t+1)
  let size t := fixLen (selectedCodec S t)
  let width t := lenA (degree (m t)) (modulusBits (m t)) (digits (m t)) 1
  let span t := (columns (m t)+1)*width t+3
  let countR t := (Enum.list (α := Input (t+1))).length
  let countW t := (Enum.list (α := Input (t+1) × BI (degree (m t)) (digits (m t)))).length
  let P t := size t+1 + ((countR t*span t+1)+(countW t*span t+1))
  have hs : PolyCost size 23 := selected_width_degree S hS
  have hd := (columns_upper S).succIndex
  have hw : PolyCost width 8 := ((PolyCost.const 1).mul ((PolyCost.const 2).mul
    (digits_upper S).succIndex)).mul ((ring_upper S).succIndex.mul (width_upper S).succIndex)
  have spanB := ((hd.add (PolyCost.const 1)).mul hw).add (PolyCost.const 3)
  have rB : PolyCost countR 1 := by
    simp only [countR,Input,Algo.len_fin]
    exact PolyCost.index.succIndex.mul (PolyCost.const 8)
  have wB : PolyCost countW 9 := by
    change PolyCost (fun t => (Enum.list (α := Input (t+1) × Fin 2 × Fresh.Col (digits (m t)) × Fin (digits (m t)) × Fin (degree (m t)))).length) _
    simp only [Enum.length_prod,Algo.len_fin]
    exact (PolyCost.index.succIndex.mul (PolyCost.const 8)).mul ((PolyCost.const 2).mul (((PolyCost.const 2).mul (digits_upper S).succIndex).mul
      ((digits_upper S).succIndex.mul (ring_upper S).succIndex)))
  have hp : PolyCost P 23 := (hs.add (PolyCost.const 1)).add
    (((rB.mul spanB).add (PolyCost.const 1)).add ((wB.mul spanB).add (PolyCost.const 1)))
  refine ⟨P,_,hp,hp.mul (((PolyCost.const 2).mul (hs.add hp)).add (PolyCost.const 5)),?_⟩
  intro t i g
  have off : offset S t ≤ size t := by
    change _ ≤ (fixLen (keyCodec S t) + (8*(t+1) + (fixLen (c0Codec S t) + _))) + _
    dsimp only [offset]
    omega
  obtain ⟨free,exactCount⟩ := selectedRowStreams_count S t i
  have count : g.pcount ≤ P t := by
    change (selectedRowStreams S t i).pcount ≤ _
    rw [exactCount]
    change offset S t + 3 + (countR t + countW t)*span t ≤ _
    dsimp only [P]
    rw [Nat.add_mul]
    omega
  refine ⟨free,count,?_⟩
  apply (timeBoundT_le_pcount _ free _ (M := size t) (by intro j; fin_cases j <;> simp [size])).trans
  gcongr


end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids
