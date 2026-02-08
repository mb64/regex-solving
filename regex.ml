
open StdLabels

let (let*) xs f = List.concat_map ~f xs
let (let+) xs f = List.map ~f xs
let guard cond = if cond then [()] else []
let minimum ~cmp = function
  | [] -> failwith "minimum: empty list"
  | x::xs -> List.fold_left ~f:(fun acc x -> if cmp acc x > 0 then x else acc) ~init:x xs
let comparing f x y = compare (f x) (f y)

module Regex = struct
  type 'a t = Lit of 'a | Choice of 'a t list | Seq of 'a t list | Star of 'a t

  let eps = Seq []
  let zero = Choice []

  let seq xs = 
    if List.exists ~f:(fun x -> x = zero) xs then zero else
    match List.concat_map ~f:(function Seq xs -> xs | x -> [x]) xs with
    | [x] -> x
    | xs -> Seq xs

  let choice xs =
    match List.sort_uniq ~cmp:compare @@ List.concat_map ~f:(function Choice xs -> xs | x -> [x]) xs with
    | [x] -> x
    | xs -> Choice xs

  let star = function
    | Choice [] -> eps
    | Star x -> Star x
    | x -> Star x

  let ( * ) x y = seq [x;y]
  let ( + ) x y = choice [x;y]

  let example = Star (Lit 'a') * Star (Lit 'b')

  let rec subst f = function
    | Lit a -> Lit (f a)
    | Choice xs -> Choice (List.map ~f:(subst f) xs)
    | Seq xs -> Seq (List.map ~f:(subst f) xs)
    | Star x -> Star (subst f x)

  let of_list xs = seq (List.map ~f:(fun a -> Lit a) xs)

  let rec nullable = function
    | Lit _ -> false
    | Choice xs -> List.exists ~f:nullable xs
    | Seq xs -> List.for_all ~f:nullable xs
    | Star _ -> true

  let first_chars r =
    let rec go acc = function
      | Lit x -> x :: acc
      | Choice xs -> List.fold_left ~f:go ~init:acc xs
      | Seq xs ->
          let rec go_seq acc =
            function [] -> acc | x::xs -> if nullable x then go_seq (go acc x) xs else go acc x in
          go_seq acc xs
      | Star x -> go acc x in
    go [] r |> List.sort_uniq ~cmp:compare

  let pp pp_char =
    let rec atom fmt = function
      | Lit a -> pp_char fmt a
      | Choice [] -> Format.fprintf fmt "0"
      | Choice xs -> Format.fprintf fmt "@[(%a)@]" pp_choice_list xs
      | Seq [] -> Format.fprintf fmt "ε"
      | Seq xs -> Format.fprintf fmt "@[(%a)@]" pp_seq_list xs
      | Star x -> Format.fprintf fmt "%a*" atom x
    and term fmt = function
      | Lit a -> pp_char fmt a
      | Choice [] -> Format.fprintf fmt "0"
      | Choice xs -> Format.fprintf fmt "@[%a@]" pp_choice_list xs
      | Seq [] -> Format.fprintf fmt "ε"
      | Seq xs -> Format.fprintf fmt "@[%a@]" pp_seq_list xs
      | Star x -> Format.fprintf fmt "%a*" atom x
    and pp_choice_list fmt = Format.pp_print_list ~pp_sep:(fun out () -> Format.fprintf out " + ") term fmt
    and pp_seq_list fmt = Format.pp_print_list atom fmt in
    term
end

module type AbstractNFA = sig
  type 'a t
  type state

  val start : 'a t -> state
  val trans : 'a t -> state -> ('a * state) list
  val final : 'a t -> state -> bool
end

module type AbstractDFA = sig
  type 'a t
  type state

  val start : 'a t -> state
  (* Postcondition: the list is an assoc. list *)
  val trans : 'a t -> state -> ('a * state) list
  val final : 'a t -> state -> bool
end

module NFA = struct
  open Regex

  type state = int
  type 'a t = { start: state; final: state list; trans: (state * 'a * state) list }

  let subst f nfa =
    { start = nfa.start
    ; final = nfa.final
    ; trans = List.map nfa.trans ~f:(fun (q,a,q') -> (q,f a,q')) }

  let rec derivative a = function
    | Lit a' -> if a = a' then [eps] else []
    | Choice xs -> List.concat_map ~f:(derivative a) xs
    | Seq xs ->
        let rec deriv_seq = function
          | [] -> []
          | x::xs -> List.map ~f:(fun d -> d * Seq xs) (derivative a x) @ if nullable x then deriv_seq xs else [] in
        deriv_seq xs
    | Star x -> List.map ~f:(fun d -> d * Star x) (derivative a x)

  let of_regex r =
    let table = Hashtbl.create 10 in
    let trans = ref [] in
    let final = ref [] in
    let rec state_for r =
      if Hashtbl.mem table r then Hashtbl.find table r else
      let q = Hashtbl.length table in
      Hashtbl.add table r q;
      if nullable r then final := q :: !final;
      List.iter (first_chars r) ~f:(fun a ->
        List.iter (derivative a r) ~f:(fun r' ->
          let q' = state_for r' in
          trans := (q, a, q') :: !trans));
      q in
    let start = state_for r in
    { start; final = !final; trans = List.sort_uniq ~cmp:compare !trans }

  let num_states nfa =
    List.sort_uniq ~cmp:compare
      (nfa.start :: nfa.final @ List.concat_map ~f:(fun (q,_,q') -> [q;q']) nfa.trans)
    |> List.length

  (* to satisfy AbstractNFA *)
  let start (nfa : 'a t) = nfa.start
  let trans (nfa : 'a t) q = List.concat_map ~f:(fun (pre,a,q') -> if q = pre then [(a,q')] else []) nfa.trans
  let final (nfa : 'a t) q = List.mem q ~set:nfa.final

  let trans_rev (nfa: 'a t) q = List.concat_map ~f:(fun (q',a,post) -> if q = post then [(a,q')] else []) nfa.trans

  (* Assumes every state is both reachable and backwards reachable *)
  let to_regex (nfa : 'a t) : 'a Regex.t =
    (* final : (state * 'a Regex.t) list
       trans : (state * 'a Regex.t * state) list
     *)
    let rec go k final trans =
      if k = 1 then begin
        List.iter final ~f:(fun (q,_) -> assert (q = nfa.start));
        List.iter trans ~f:(fun (q,_,q') -> assert (q = q' && q' = nfa.start));
        star (choice (List.map ~f:(fun (_,r,_) -> r) trans))
            * choice (List.map ~f:(fun (_,r) -> r) final)
      end else begin
        (* 1. compute in + out degree *)
        let indeg = Hashtbl.create 10 in
        let outdeg = Hashtbl.create 10 in
        let inc table q =
          if q <> nfa.start then
          if Hashtbl.mem table q then
            Hashtbl.replace table q Stdlib.(1 + Hashtbl.find table q)
          else
            Hashtbl.add table q 1 in
        List.iter final ~f:(fun (q,_) -> inc outdeg q);
        List.iter trans ~f:(fun (q,_,q') -> if q <> q' then (inc outdeg q; inc indeg q'));

        (* 2. find the cheapest state *)
        let state =
          Hashtbl.to_seq_keys outdeg
          |> List.of_seq
          |> minimum ~cmp:(comparing Stdlib.(fun x -> Hashtbl.find indeg x * Hashtbl.find outdeg x)) in
        let self_edges =
          List.filter trans ~f:(fun (q,_,q') -> q = state && q' = state) in
        let in_edges =
          List.filter trans ~f:(fun (q,_,q') -> q <> state && q' = state) in
        let out_edges =
          List.filter trans ~f:(fun (q,_,q') -> q = state && q' <> state) in
        let out_final =
          List.filter final ~f:(fun (q,_) -> q = state) in

        (* 3. eliminate it *)
        let self_loop = star (choice (List.map self_edges ~f:(fun (_,r,_) -> r))) in
        let new_edges =
          let* (q,a,_) = in_edges in let* (_,b,q') = out_edges in [(q,a*self_loop*b,q')] in
        let new_final =
          let* (q,a,_) = in_edges in let* (_,r) = out_final in [(q,a*self_loop*r)] in

        let old_final =
          List.filter final ~f:(fun (q,_) -> q <> state) in
        let old_edges =
          List.filter trans ~f:(fun (q,_,q') -> q <> state && q' <> state) in

        go (k-1) (old_final @ new_final) (old_edges @ new_edges)
      end in
    let final = List.map ~f:(fun q -> (q, eps)) nfa.final in
    let trans = List.map ~f:(fun (q,a,q') -> (q,Lit a,q')) nfa.trans in
    go (num_states nfa) final trans

end

module DFA = struct
  open Regex

  type state = int
  type 'a t = { start: state; final: state -> bool; trans: state -> ('a * state) list }

  let rec derivative a = function
    | Lit a' -> if a = a' then eps else zero
    | Choice xs -> choice (List.map ~f:(derivative a) xs)
    | Seq xs ->
        let rec deriv_seq = function
          | [] -> zero
          | x::xs when nullable x -> derivative a x * Seq xs + deriv_seq xs
          | x::xs -> derivative a x * Seq xs in
        deriv_seq xs
    | Star x -> derivative a x * Star x

  let of_regex r =
    let table = Hashtbl.create 10 in
    let trans = Hashtbl.create 10 in
    let final = Hashtbl.create 10 in
    let rec state_for r =
      if Hashtbl.mem table r then Hashtbl.find table r else
      let q = Hashtbl.length table in
      Hashtbl.add table r q;
      if nullable r then Hashtbl.add final q ();
      List.iter (first_chars r) ~f:(fun a ->
        let q' = state_for (derivative a r) in
        Hashtbl.add trans q (a,q'));
      q in
    let start = state_for r in
    { start
    ; final = (fun q -> Hashtbl.mem final q)
    ; trans = (fun q -> Hashtbl.find_all trans q)
    }

  (* all (reachable) states of the dfa *)
  let all_states dfa : state list =
    let table = Hashtbl.create 10 in
    let rec go q =
      if not (Hashtbl.mem table q) then begin
        Hashtbl.add table q ();
        List.iter (dfa.trans q) ~f:(fun (_,q') -> go q')
      end in
    go dfa.start;
    List.of_seq (Hashtbl.to_seq_keys table)

  (* which states are actually backwards-reachable? *)
  let nonzero_states dfa : (state, bool) Hashtbl.t =
    let table = Hashtbl.create 10 in
    let states = all_states dfa in
    List.iter states ~f:(fun q -> Hashtbl.add table q false);
    let changed = ref true in
    while !changed do
      changed := false;
      List.iter states ~f:(fun q ->
        let res = dfa.final q || List.exists ~f:(fun (_,q') -> Hashtbl.find table q') (dfa.trans q) in
        if res <> Hashtbl.find table q then begin
          changed := true;
          Hashtbl.replace table q res
        end)
    done;
    table

  (* for convenience we also prune to only relevant states *)
  let to_nfa (dfa : 'a t) : 'a NFA.t =
    let states = all_states dfa in
    let nonzero = nonzero_states dfa in
    { NFA.start = dfa.start
    ; final = List.filter ~f:(fun q -> dfa.final q) states
    ; trans =
        let* q = states in
        let* () = guard (Hashtbl.find nonzero q) in
        let* (a,q') = dfa.trans q in
        let* () = guard (Hashtbl.find nonzero q') in
        [(q,a,q')]
    }

  (* this would be nicer if we also minimized *)
  let to_regex (dfa : 'a t) : 'a Regex.t =
    NFA.to_regex (to_nfa dfa)

  (* to satisfy AbstractNFA, AbstractDFA *)
  let start (dfa : 'a t) = dfa.start
  let trans (dfa : 'a t) q = dfa.trans q
  let final (dfa : 'a t) q = dfa.final q

end

(* The powerset construction turns an NFA into a DFA, abstractly *)
module Powerset (Nfa : AbstractNFA) : AbstractDFA with type 'a t = 'a Nfa.t = struct
  module Set = Set.Make (struct type t = Nfa.state let compare = compare end)
  type state = Set.t
  type 'a t = 'a Nfa.t

  let start (nfa : 'a t) = Set.singleton (Nfa.start nfa)
  let trans (nfa : 'a t) q =
    let all_trans = List.concat_map ~f:(Nfa.trans nfa) (Set.to_list q) in
    all_trans
      |> List.map ~f:(fun (a,_) -> a)
      |> List.sort_uniq ~cmp:compare
      |> List.map ~f:(fun a ->
          let qs' = all_trans
            |> List.filter ~f:(fun (a',_) -> a' = a)
            |> List.map ~f:(fun (_,q') -> q') in
          (a, Set.of_list qs'))
  let final (nfa : 'a t) q = Set.exists (Nfa.final nfa) q
end

module Compare (Nfa : AbstractNFA) (Dfa : AbstractDFA) = struct

  let subseteq (type a) (nfa : a Nfa.t) (dfa : a Dfa.t) : (unit, a list) result =
    let lte_table = Hashtbl.create 10 in
    let empty_table = Hashtbl.create 10 in
    let exception Mismatch of a list in
    let rec lte prefix x y =
      if Hashtbl.mem lte_table (x,y) then () else
      let _ = () in (* wuh *)
      Hashtbl.add lte_table (x,y) ();
      if Nfa.final nfa x && not (Dfa.final dfa y) then raise (Mismatch prefix) else
      let x_out = Nfa.trans nfa x in
      let y_out = Dfa.trans dfa y in
      List.iter x_out ~f:(fun (a,x') -> match List.assoc_opt a y_out with
        | None -> empty (a::prefix) x'
        | Some y' -> lte (a::prefix) x' y')
    and empty prefix x =
      if Hashtbl.mem empty_table x then () else
      let _ = () in (* wuh *)
      Hashtbl.add empty_table x ();
      if Nfa.final nfa x then raise (Mismatch prefix) else
      let x_out = Nfa.trans nfa x in
      List.iter x_out ~f:(fun (a,x') -> empty (a::prefix) x') in
    try lte [] (Nfa.start nfa) (Dfa.start dfa); Ok ()
    with Mismatch trace -> Error (List.rev trace)

end

module RegexSimplify = struct
  (* a couple basic rewrite rules *)
  (* there could be lots more *)

  open Regex

  let subseteq (type a) (lhs : a Regex.t) (rhs : a Regex.t) : bool =
    let nfa = NFA.of_regex lhs in
    let dfa = DFA.of_regex rhs in
    let module Cmp = Compare (NFA) (DFA) in
    match Cmp.subseteq nfa dfa with
    | Ok () -> true
    | Error _ -> false

  let simpl_choice =
    let rec go acc = function
      | [] -> None
      | x::xs ->
          let no_x = Regex.choice (acc @ xs) in
          if subseteq x no_x then Some no_x else go (x::acc) xs in
    function Choice xs -> go [] xs | _ -> None

  let simpl_star = function
    | Choice [Seq []; Seq [a; Star a']] when a = a' -> Some (Star a)
    | Choice [Seq [a; Star a']; Seq []] when a = a' -> Some (Star a)
    | _ -> None

  let combine f g x =
    match f x with Some x' -> Some x' | None -> g x

  let rec simpl_deep x =
    let rec simpl_list = function
      | [] -> None
      | x::xs ->
          match simpl_deep x with
          | Some x' -> Some (x'::xs)
          | None -> match simpl_list xs with
              | Some xs' -> Some (x::xs')
              | None -> None in
    let simpl_children = function
      | Lit _ -> None
      | Star x -> Option.map (fun x -> Star x) (simpl_deep x)
      | Choice xs -> Option.map (fun xs -> choice xs) (simpl_list xs)
      | Seq xs -> Option.map (fun xs -> seq xs) (simpl_list xs) in
    combine simpl_choice (combine simpl_star simpl_children) x

  let rec simpl x =
    match simpl_deep x with
    | Some x' -> simpl x'
    | None -> x

end

module NondetSemigroup = struct
  (* weird nondeterministic semigroup thing *)

  open Regex

  type s = int * int
  type 'a t = { nullable: bool; final: s list; char: ('a * s) list; compose: s -> s -> s option }


  let of_regex (type a) (r : a Regex.t) : a t =
    let nfa = NFA.of_regex r in
    { nullable = nullable r
    ; final = List.map ~f:(fun f -> (nfa.start, f)) nfa.final
    ; char = List.map ~f:(fun (q, a, q') -> (a, (q,q'))) nfa.trans
    ; compose = fun (q0,q0') (q1,q1') -> if q0' = q1 then Some (q0,q1') else None
    }

end

let dynarray default =
  object (self)
    val mutable length = 0
    val mutable backing = Array.make 10 default

    method length = length
    method capacity = Array.length backing
    method get i = assert (i < length); backing.(i)
    method reserve c =
      if c <= self#capacity then () else
      let new_length = max c (2 * self#capacity) in
      let new_array = Array.make new_length default in
      Array.blit ~src:backing ~src_pos:0 ~dst:new_array ~dst_pos:0 ~len:length;
      backing <- new_array
    method push v =
      let i = length in
      self#reserve (length + 1); length <- length + 1;
      backing.(i) <- v;
      i
  end

module Semigroup = struct
  type s = int
  type 'a t = { nullable: bool; size: int; final: s list; char: ('a * s) list; compose: s -> s -> s }

  let of_regex (type a) (r : a Regex.t) : a t =
    let nondet = NondetSemigroup.of_regex r in
    let module Set = Set.Make (struct type t = NondetSemigroup.s let compare = compare end) in
    let module SetMap = Map.Make (Set) in
    let module CharMap = Map.Make (struct type t = a let compare = compare end) in

    let table = ref SetMap.empty in
    let array = dynarray Set.empty in
    let final = ref [] in

    let is_final =
      let final = Set.of_list nondet.final in
      fun set -> not (Set.disjoint set final) in

    let compose_set set set' = Set.of_list @@
      let* s = Set.to_list set in
      let* s' = Set.to_list set' in
      Option.to_list (nondet.compose s s') in
    let compose q q' =
      SetMap.find (compose_set (array#get q) (array#get q')) !table in

    let rec go set =
      if SetMap.mem set !table then SetMap.find set !table else
      let q = array#push set in
      table := SetMap.add set q !table;
      if is_final set then final := q :: !final;
      SetMap.iter (fun set' _ -> 
        ignore (go (compose_set set set')); ignore (go (compose_set set' set))) !table;
      q in

    let char_map =
      nondet.char
      |> List.fold_left ~init:CharMap.empty ~f:(fun m (a,s) ->
          match CharMap.find_opt a m with
          | None -> CharMap.add a (Set.singleton s) m
          | Some set -> CharMap.add a (Set.add s set) m)
      |> CharMap.map go in

    { nullable = nondet.nullable
    ; size = array#length
    ; final = !final
    ; char = CharMap.bindings char_map
    ; compose }

  let to_dfa (semigroup : 'a t) : 'a DFA.t =
    (* shift the indexing by 1 to add a new start state *)
    let start = 0 in
    let final q = if q = 0 then semigroup.nullable else List.mem ~set:semigroup.final (q-1) in
    let trans q =
      let* (a,s) = semigroup.char in
      if q = 0 then [(a,s+1)] else [(a,semigroup.compose (q-1) s + 1)] in
    { DFA.start; final; trans }

  let to_nfa (semigroup : 'a t) : 'a NFA.t =
    DFA.to_nfa (to_dfa semigroup)

  let to_regex (semigroup : 'a t) : 'a Regex.t =
    DFA.to_regex (to_dfa semigroup)

end

type symbolic = S_true | S_false | S_lit of Minisat.Lit.t

class sat =
  object (self)
    val solver = Minisat.create ()
    val mutable counter = 1

    method fresh_lit =
      let l = Minisat.Lit.make counter in
      counter <- counter + 1;
      Minisat.ensure_lit_exists solver l;
      l

    method solver = solver
    method solve = Minisat.solve solver
    method value l = Minisat.value solver l
    method value_at_level_0 l = Minisat.value_at_level_0 solver l
    method add_clause l = Minisat.add_clause_l solver l

    method assert_ s = match s with
      | S_true -> ()
      | S_false -> raise Minisat.Unsat
      | S_lit l -> Minisat.add_clause_l solver [l]

    method not s = match s with
      | S_true -> S_false
      | S_false -> S_true
      | S_lit l -> S_lit (Minisat.Lit.neg l)
    method neg s = self#not s

    method all_lits xs =
      match xs with
      | [] -> S_true
      | [x] -> S_lit x
      | _ ->
          let result = self#fresh_lit in
          List.iter xs ~f:(fun x -> Minisat.add_clause_l solver [Minisat.Lit.neg result; x]);
          Minisat.add_clause_l solver (result :: List.map ~f:Minisat.Lit.neg xs);
          S_lit result

    method all xs =
      if List.exists ~f:(fun x -> x = S_false) xs then raise Minisat.Unsat;
      self#all_lits (List.filter_map xs ~f:(function S_lit l -> Some l | _ -> None))

    method any_lits xs =
      self#not (self#all_lits (List.map ~f:Minisat.Lit.neg xs))

    method any xs =
      self#not (self#any (List.map ~f:self#not xs))

    method and_ x y = self#all [x;y]
    method or_ x y = self#any [x;y]
    method implies x y = self#or_ (self#not x) y

  end

module Matching = struct

  type var = string
  type 'a extended = Lit of 'a | Var of string

  let pp_extended pp_char fmt = function
    | Lit a -> pp_char fmt a
    | Var v -> Format.fprintf fmt "%s" v

  let subst f = Regex.subst (function Lit l -> l | Var v -> f v)

  (* Goal:
    Given:
      r : 'a extended Regex.t
      lower : 'a Regex.t
      upper : 'a Regex.t
    Find:
      sol : var -> 'a Regex.t
    such that 
      lower <= subst sol r <= upper
  *)

  let all_vars (r : 'a extended Regex.t) : var list =
    let open Regex in
    let rec go acc = function
      | Lit (Var v) -> v :: acc
      | Lit _ -> acc
      | Choice xs -> List.fold_left ~f:go ~init:acc xs
      | Seq xs -> List.fold_left ~f:go ~init:acc xs
      | Star x -> go acc x in
    List.sort_uniq ~cmp:compare (go [] r)

  let all_vars_nfa (nfa : 'a extended NFA.t) : var list =
    List.concat_map nfa.trans ~f:(function (_,Var v,_) -> [v] | _ -> [])
      |> List.sort_uniq ~cmp:compare

  type soln = var -> Semigroup.s option -> bool
  type clause = (var * Semigroup.s option) list

  (* Given a parameterized regex and candidate solution, we can make an NFA for it. *)
  module ExtendedNFA = struct

    type 'a t =
      { nfa: 'a extended NFA.t
      ; semigroup: 'a Semigroup.t
      ; soln: soln }

    (* meaning:
      Pure q: any state epsilon away from q
      Prefixed(v,s,q): after consuming a string w of positive length, such that s<>w matches v, you will reach Pure q

      epsilon closure usually makes each transition into: a eps*
      we instead factorize it as eps* a
      this is so that there's still a single start state
     *)
    type state = Pure of NFA.state | Prefixed of var * Semigroup.s * NFA.state

    (* epsilon closure *)
    let closure enfa (q : NFA.state) : NFA.state list =
      let module Set = Set.Make (struct type t = NFA.state let compare = compare end) in
      let closure = ref Set.empty in
      let rec go q =
        if not (Set.mem q !closure) then begin
          closure := Set.add q !closure;
          List.iter (NFA.trans enfa.nfa q) ~f:(function
            | (Var v, q') when enfa.soln v None -> go q'
            | _ -> ())
        end in
      go q;
      Set.to_list !closure

    let start enfa = Pure (NFA.start enfa.nfa)

    let trans enfa =
      let prefixed_state a v s q =
        if enfa.soln v (Some s) then [(a, Prefixed(v,s,q)); (a, Pure q)] else [(a, Prefixed(v,s,q))] in
      let semigroup = enfa.semigroup in
      function
      | Pure q -> begin
          let* q = closure enfa q in
          let* (a,q') = NFA.trans enfa.nfa q in
          match a with
          | Lit a -> [(a,Pure q')]
          | Var v -> let* (a,s) = semigroup.char in prefixed_state a v s q'
          end
      | Prefixed(v,s,q) ->
          let* (a,s') = semigroup.char in
          prefixed_state a v (semigroup.compose s s') q

    let final enfa = function
      | Pure q -> List.exists ~f:(NFA.final enfa.nfa) (closure enfa q)
      | Prefixed _ -> false
  end

  (* process a counterexample that we want to remove from the regex.

     cex_trace: trace that nfa[soln] parses, and we don't want it to parse
     output: a clause
   *)
  let remove (type a)
             (cex_trace : a list)
             (nfa : a extended NFA.t)
             (semigroup : a Semigroup.t)
             (soln : soln) : clause =
    let open ExtendedNFA in
    let module Map = Map.Make(struct type t = state let compare = compare end) in

    let prefixed_state acc v s q : (state * clause) list =
      if soln v (Some s) then [(Prefixed(v,s,q), acc); (Pure q, (v,Some s)::acc)]
      else [(Prefixed(v,s,q), acc)] in

    (* epsilon closure *)
    let closure acc q : (NFA.state * clause) list =
      let module M = Stdlib.Map.Make (struct type t = NFA.state let compare = compare end) in
      let closure = ref M.empty in
      let rec go acc q =
        if not (M.mem q !closure) then begin
          closure := M.add q acc !closure;
          List.iter (NFA.trans nfa q) ~f:(function
            | (Var v, q') when soln v None -> go ((v,None)::acc) q'
            | _ -> ())
        end in
      go acc q;
      M.bindings !closure in

    let step acc s (a : a) : (state * clause) list = match s with
      | Pure q -> begin
          let* (q, acc) = closure acc q in
          let* (a',q') = NFA.trans nfa q in
          match a' with
          | Lit a' -> if a = a' then [(Pure q', acc)] else []
          | Var v ->
            begin match List.assoc_opt a semigroup.char with
            | None -> []
            | Some s -> prefixed_state acc v s q'
            end
          end
      | Prefixed(v, s, q) ->
          match List.assoc_opt a semigroup.char with
          | None -> []
          | Some s' -> prefixed_state acc v (semigroup.compose s s') q in

    let stepm m a =
      Map.of_list @@ let* (s,acc) = Map.bindings m in step acc s a in
    let init = Map.singleton (Pure nfa.start) [] in
    let assert_nonempty = function
      | [] -> failwith "Not actually a cex trace!"
      | x :: _ -> x in
    assert_nonempty @@
    let* (s, acc) = List.fold_left ~f:stepm ~init cex_trace |> Map.bindings in
    let* q = match s with Pure q -> [q] | Prefixed _ -> [] in
    let* (q, acc) = closure acc q in
    let* () = guard (List.mem q ~set:nfa.final) in
    [acc]

  let add_trace (type a)
                (cex_trace : a list)
                (nfa : a extended NFA.t)
                (semigroup : a Semigroup.t)
                (soln : soln)
                (overapprox : soln) : clause =
    (* there's a graph whose nodes are pairs (idx,q).
       enumerate all reachable (idx,q) pairs.
       then, enumerate all plausible edges from a reachable pair to an
       unreachable pair.
       for any candidate solution, this is always a cut so always a requirement
     *)
    let cex_trace = Array.of_list cex_trace in
    let n = Array.length cex_trace in

    (* precompute non-epsilon variable transitions *)
    let cex_semigroup = Array.map ~f:(fun a -> List.assoc a semigroup.char) cex_trace in
    let var_trans = Hashtbl.create 10 in
    let var_trans_rev_overapprox = Hashtbl.create 10 in
    let all_vars = all_vars_nfa nfa in
    for i = 0 to n - 1 do
      let s = ref None in
      for j = i + 1 to n do
        let s' = match !s with
          | Some s -> semigroup.compose s cex_semigroup.(j-1)
          | None -> cex_semigroup.(j-1) in
        List.iter all_vars ~f:(fun v ->
          if soln v (Some s') then
            Hashtbl.add var_trans (v,i) j;
          if overapprox v (Some s') then
            Hashtbl.add var_trans_rev_overapprox (v,j) i);
        s := Some s'
      done
    done;

    (* all reachable (idx,q) pairs *)
    let reachable = Hashtbl.create 10 in begin
      let rec go i q =
        if not (Hashtbl.mem reachable (i,q)) then begin
          Hashtbl.add reachable (i,q) ();
          List.iter (NFA.trans nfa q) ~f:(function
            | (Lit a,q') when i <> n && a = cex_trace.(i) ->
                go (i+1) q'
            | (Var v,q') ->
                if soln v None then go i q';
                List.iter (Hashtbl.find_all var_trans (v,i)) ~f:(fun j -> go j q')
            | _ -> ())
        end in
      go 0 nfa.start
    end;

    (* all plausibly-backwards-reachable (idk,q) pairs
     * this is an overapproximation of the set of backwards-reachable nodes
     *)
    let reachable_rev = Hashtbl.create 10 in begin
      let rec go i q =
        if not (Hashtbl.mem reachable_rev (i,q)) then begin
          Hashtbl.add reachable_rev (i,q) ();
          List.iter (NFA.trans_rev nfa q) ~f:(function
            | (Lit a,q') when i <> 0 && a = cex_trace.(i-1) ->
                go (i-1) q'
            | (Var v,q') ->
                if overapprox v None then go i q';
                List.iter (Hashtbl.find_all var_trans_rev_overapprox (v,i)) ~f:(fun j -> go j q')
            | _ -> ())
        end in
      List.iter ~f:(go n) nfa.final
    end;

    (* sanity check: this is actually a counterexample *)
    List.iter nfa.final ~f:(fun q ->
      assert (not (Hashtbl.mem reachable (n,q))));

    (* enumerate all edges reachable -X-> plausibly backwards reachable.
       one of these edges needs to be added.
       this is maybe a very big clause. is there a reasonable way to shrink it?
     *)
    let rec sum_from i j =
      if i + 1 = j then cex_semigroup.(i)
      else semigroup.compose cex_semigroup.(i) (sum_from (i+1) j) in
    List.sort_uniq ~cmp:compare @@
    let* ((i,q),()) = List.of_seq (Hashtbl.to_seq reachable) in
    let* (a,q') = NFA.trans nfa q in
    match a with Lit _ -> [] | Var v ->
    let* j = Hashtbl.find_all var_trans (v,i) in
    let* () = guard (Hashtbl.mem reachable_rev (j,q')) in
    [(v, if i = j then None else Some (sum_from i j))]

  (* check the upper bound for a potential solution.
     returns either Ok() or Error(clause).
   *)
  let check_upper_bound (nfa : 'a extended NFA.t)
                        (semigroup : 'a Semigroup.t)
                        (soln : soln)
                        (upper_bound : 'a DFA.t) : (unit, clause) result =
    let open ExtendedNFA in
    let enfa = { nfa; semigroup; soln } in
    let module Cmp = Compare (ExtendedNFA) (DFA) in
    match Cmp.subseteq enfa upper_bound with
    | Ok () -> Ok ()
    | Error trace -> 
        Error (remove trace nfa semigroup soln)

  (* check the lower bound for a potential solution.
     returns either Ok() or Error(clauses).
   *)
  let check_lower_bound (nfa : 'a extended NFA.t)
                        (semigroup : 'a Semigroup.t)
                        (soln : soln)
                        (overapprox : soln)
                        (lower_bound : 'a NFA.t) : (unit, clause) result =
    let open ExtendedNFA in
    let enfa = { nfa; semigroup; soln } in
    let module Cmp = Compare (NFA) (Powerset (ExtendedNFA)) in
    match Cmp.subseteq lower_bound enfa with
    | Ok () -> Ok ()
    | Error cex_trace ->
        Error (add_trace cex_trace nfa semigroup soln overapprox)

  let solve_inner
            (lower : 'a Regex.t)
            (sketch : 'a extended Regex.t)
            (upper : 'a Regex.t) : ((var * 'a Semigroup.t) list, unit) result =
    let semigroup = Semigroup.of_regex upper in
    let lower = NFA.of_regex lower in
    let upper = DFA.of_regex upper in
    let nfa = NFA.of_regex sketch in
    let all_vars = all_vars sketch in

    (* initialize solver and vars *)
    let solver = new sat in
    let var_table = Hashtbl.create 10 in
    List.iter all_vars ~f:(fun v ->
      for s = 0 to semigroup.size - 1 do
        Hashtbl.add var_table (v, Some s) solver#fresh_lit
      done;
      Hashtbl.add var_table (v, None) solver#fresh_lit);
    let to_lit v s = Hashtbl.find var_table (v,s) in
    let to_neg_lit v s = Minisat.Lit.neg (to_lit v s) in

    (* find solution *)
    let rec loop () =
      solver#solve;
      let soln v s =
        let l = Hashtbl.find var_table (v,s) in
        solver#value l <> Minisat.V_false in
      let overapprox v s =
        let l = Hashtbl.find var_table (v,s) in
        solver#value_at_level_0 l <> Minisat.V_false in
      match check_upper_bound nfa semigroup soln upper with
      | Error clause ->
          solver#add_clause (List.map ~f:(fun (v,s) -> to_neg_lit v s) clause);
          loop ()
      | Ok () ->
          match check_lower_bound nfa semigroup soln overapprox lower with
          | Error clause ->
              solver#add_clause (List.map ~f:(fun (v,s) -> to_lit v s) clause);
              loop ()
          | Ok () -> soln in

    (* turn it into semigroups *)
    try
      let soln = loop () in
      Ok (List.map all_vars ~f:(fun v ->
        let rec loop acc i =
          if i = semigroup.size then acc else
          if soln v (Some i) then loop (i::acc) (i+1) else loop acc (i+1) in
        let final = loop [] 0 in
        let nullable = soln v None in
        (v, { semigroup with final; nullable })))
    with Minisat.Unsat -> Error ()

  let solve s r s' =
    Format.set_margin Format.pp_infinity;
    Format.set_max_indent (Format.get_margin () - 10);
    Format.printf "Solving %a ≤ %a ≤ %a ...\n"
      (Regex.pp Format.pp_print_char) s
      (Regex.pp (pp_extended Format.pp_print_char)) r
      (Regex.pp Format.pp_print_char) s';
    match solve_inner s r s' with
    | Error () ->
        Format.printf "No solution!\n"; Error ()
    | Ok soln ->
        Format.printf "Found solution:\n";
        Ok(List.map soln ~f:(fun (v,semigroup) ->
          let regex = RegexSimplify.simpl @@ Semigroup.to_regex semigroup in
          Format.printf "  %s = %a\n" v (Regex.pp Format.pp_print_char) regex;
          (v, regex)))

  let solve_eq r s = solve s r s

  (* TODO:
    0. [.] Make sure this works actually
    1. [x] Check lower bound, generating counterexample
    2. [x] Import minisat and set up SAT solver loop
    3. [x] Encode counterexample parsing in SAT
    4. [x] Convert solution to a regex
    5. [ ] DFA minimization
   *)

  (* for convenience *)
  module Sym = struct
    let lit a = Regex.Lit (Lit a)
    let var v = Regex.Lit (Var v)
    let a = lit 'a'
    let b = lit 'b'
    let x = var "X"
    let y = var "Y"
    include Regex
  end

  module Const = struct
    let lit a = Regex.Lit a
    let a = lit 'a'
    let b = lit 'b'
    include Regex
  end
end


