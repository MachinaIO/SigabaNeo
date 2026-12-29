import PE.ExpLUT.StableRewind

/-! # A linear-time Component for stable routing over arbitrary words -/

namespace AdvancedCryptography.ExpLUT.Arch.StableRoute
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.ComponentMachines
open FrameRead (Word Cmd changeTape readNext readEnd clearLast)
open PaddedFlood (idle right left erase overwrite)

def bits (K : ℕ) (xs : List ℕ) : Word := xs.flatMap (Component.bitsBE K)

theorem length_bits (K : ℕ) (xs : List ℕ) : (bits K xs).length = xs.length * K := by
  unfold bits
  induction xs with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,Component.length_bitsBE,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

def chunks (K : ℕ) : ℕ → Word → List ℕ
  | 0,_ => []
  | n+1,w => bitsVal (w.take K) :: chunks K n (w.drop K)

theorem chunks_length (K n : ℕ) (w : Word) : (chunks K n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [chunks,ih]

theorem chunks_bound (K n : ℕ) (w : Word) : ∀ v ∈ chunks K n w, v < 2^K := by
  induction n generalizing w with
  | zero => simp [chunks]
  | succ n ih =>
    intro v hv
    rw [chunks,List.mem_cons] at hv
    rcases hv with rfl|h
    · exact (bitsVal_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp))
    · exact ih _ v h

theorem bits_chunks (K n : ℕ) (w : Word) (hw : w.length = n*K) :
    bits K (chunks K n w) = w := by
  induction n generalizing w with
  | zero =>
    simp at hw
    subst w
    rfl
  | succ n ih =>
    rw [Nat.succ_mul] at hw
    have head : (w.take K).length = K := by rw [List.length_take, Nat.min_eq_left (by omega)]
    have tail : (w.drop K).length = n*K := by rw [List.length_drop]; omega
    change Component.bitsBE K (bitsVal (w.take K)) ++ bits K (chunks K n (w.drop K)) = _
    rw [← eq_bitsBE head rfl,ih _ tail,List.take_append_drop]

theorem chunks_bits {K : ℕ} (x : List ℕ) (hx : ∀ v ∈ x, v < 2^K) :
    chunks K x.length (bits K x) = x := by
  induction x with
  | nil => rfl
  | cons a l ih =>
    have h : (Component.bitsBE K a).length = K := Component.length_bitsBE _ _
    have hi : ∀ v ∈ l, v < 2^K := fun v hv => hx v (List.mem_cons_of_mem _ hv)
    rw [List.length_cons,chunks]
    change (bitsVal ((Component.bitsBE K a ++ bits K l).take K) ::
      chunks K l.length ((Component.bitsBE K a ++ bits K l).drop K)) = _
    rw [List.take_append_of_le_length h.ge,List.take_of_length_le h.le,
      List.drop_append_of_le_length h.ge,List.drop_eq_nil_of_le h.le,List.nil_append,ih hi,
      bitsVal_bitsBE,Nat.mod_eq_of_lt (hx a (by simp))]

def raw (a b c d x : Word) := result (a.zip b) (c.zip (d.zip x))

theorem raw_run (p r a b c d x : Word) (n : ℕ) (ha : a.length = n)
    (hb : b.length = n) (hc : c.length = n) (hd : d.length = n) (hx : x.length = n) :
    DetRun tm (ofList [p,r,a,b,c,d,x]) (3*n+2) (ofList [p,r,raw a b c d x]) := by
  have dy : (d.zip x).length = n := by simp [hd,hx]
  have val := run_exact p r (a.zip b) (c.zip (d.zip x)) (by simp [ha,hb,hc,dy])
  have fst {v : List Source} :
      v.map (fun e => e.2.1) = (v.map Prod.snd).map Prod.fst := by rw [List.map_map]; rfl
  have snd {v : List Source} :
      v.map (fun e => e.2.2) = (v.map Prod.snd).map Prod.snd := by rw [List.map_map]; rfl
  rw [fst,snd,List.map_fst_zip (by omega),List.map_snd_zip (by omega),
    List.map_fst_zip (by omega),List.map_snd_zip (by omega),List.map_fst_zip (by omega),
    List.map_snd_zip (by omega),List.length_zip,ha,hb,Nat.min_self] at val
  exact val

def routeWords (F K : ℕ) (a b c d x : List ℕ) :=
  chunks K F (raw (bits K a) (bits K b) (bits K c) (bits K d) (bits K x))

def component : Component where
  name := "StableRoute"
  params := ["F","K"]
  inputs := [pt "dst" "F" "K",pt "dstBase" "F" "K",pt "src" "F" "K",
             pt "srcBase" "F" "K",pt "data" "F" "K"]
  outputs := [pt "out" "F" "K"]
  meaning ps xs _ := [routeWords (par ps 0) (par ps 1)
    (port xs 0) (port xs 1) (port xs 2) (port xs 3) (port xs 4)]

theorem shaped : component.OutputsShaped := by
  intro ps xs ha cs _
  obtain ⟨hp,_⟩ := ha
  match ps,hp with
  | [F,K],_ =>
    refine ⟨rfl,?_⟩
    intro a h
    change a ∈ [_] at h
    rw [List.mem_singleton] at h
    subst a
    exact ⟨chunks_length _ _ _,chunks_bound _ _ _⟩

def steps (ps : List ℕ) := 3*(par ps 0 * par ps 1)+2

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 7 _)).Implements component steps := by
  refine implements_det tm component steps (fun _ => rfl) fun ps xs ha => ?_
  obtain ⟨hp,⟨hx,hs⟩,_⟩ := ha
  match ps,xs,hp,hx with
  | [F,K],[a,b,c,d,x],_,_ =>
    have ha : a.length = F := (hs _ (List.mem_cons_self ..)).1
    have hb : b.length = F := (hs _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
    have hc : c.length = F :=
      (hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).1
    have hd : d.length = F := (hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))))).1
    have he : x.length = F := (hs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))).1
    let W := raw (bits K a) (bits K b) (bits K c) (bits K d) (bits K x)
    have hw : W.length = F*K := by simp [W,raw,result,length_scatter,length_bits,ha,hb]
    let param (n : ℕ) := Component.bitsBE (Nat.size n) n
    have run := raw_run (param F) (param K) (bits K a) (bits K b) (bits K c)
      (bits K d) (bits K x) (F*K) (by rw [length_bits,ha]) (by rw [length_bits,hb])
      (by rw [length_bits,hc]) (by rw [length_bits,hd]) (by rw [length_bits,he])
    refine ⟨_,run,?_⟩
    intro i hi
    fin_cases i
    · exact absurd hi (by simp)
    · exact absurd hi (by simp)
    · exact (bits_chunks K F W hw).symm
    all_goals rfl

noncomputable def impl : Impl component where
  label := "tm"
  cost := .mul "F" "K"
  steps := steps
  size := (toComponent (MultiTapePTM.ofDeterministic tm : PM 7 _)).descLen
  machine := ⟨_,implements,by decide,le_rfl⟩
  shaped := shaped
  tight := by
    refine ⟨3,by decide,fun ps hp => ?_⟩
    match ps,hp with
    | [F,K],_ =>
      change 3*(F*K)+2 ≤ 3*(F*K+1) ∧ F*K ≤ 3*(3*(F*K)+2)
      omega

end AdvancedCryptography.ExpLUT.Arch.StableRoute
