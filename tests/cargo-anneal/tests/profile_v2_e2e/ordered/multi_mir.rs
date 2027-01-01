// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Project the public multimap controllers onto their decisions, observable
//! calls, receiver count and return value. Keep symbolic operands through
//! reborrows and copies. A call result is named by its defining block.
//! Each next loop has one symbolic iteration and an exhaustion successor.

use super::*;

pub const ROOTS: &[(&str, &str)] = &[
    ("multimap_table::MultimapTable::<'txn, K, V>::insert", "insertPair"),
    ("multimap_table::MultimapTable::<'txn, K, V>::remove", "removePair"),
    ("multimap_table::MultimapTable::<'txn, K, V>::insert_inner", "putPair"),
    ("multimap_table::MultimapTable::<'txn, K, V>::remove_inner", "cutPair"),
    ("multimap_table::MultimapTable::<'txn, K, V>::remove_all", "removeAll"),
    ("multimap_table::MultimapValue::<'a, V>::from_collection_free_on_drop", "retire"),
    ("multimap_table::MultimapTable::<'_, K, V>::range_in_bounds", "mutBounds"),
    ("multimap_table::ReadOnlyMultimapTable::<K, V>::range_in_bounds", "readBounds"),
    ("multimap_table::ReadOnlyMultimapTable::<K, V>::get_inner", "getInner"),
    ("multimap_table::ReadOnlyMultimapTable::<K, V>::get_owned", "getOwned"),
    ("multimap_table::ReadOnlyMultimapTable::<K, V>::range_owned", "rangeOwned"),
    ("<multimap_table::MultimapTable<'_, K, V> as table::ReadableTableMetadata>::len", "mutCount"),
    (
        "<multimap_table::ReadOnlyMultimapTable<K, V> as table::ReadableTableMetadata>::len",
        "readCount",
    ),
    (
        "<multimap_table::MultimapTable<'_, K, V> as multimap_table::ReadableMultimapTable<K, V>>::get",
        "mutValues",
    ),
    (
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::get",
        "readValues",
    ),
    (
        "<multimap_table::MultimapTable<'_, K, V> as multimap_table::ReadableMultimapTable<K, V>>::range",
        "mutGroups",
    ),
    (
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::range",
        "readGroups",
    ),
    ("multimap_table::ReadOnlyMultimapTable::<K, V>::range_owned", "ownedFull"),
    ("multimap_table::ReadOnlyMultimapTable::<K, V>::range_owned", "ownedPair"),
    (
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::range",
        "readFull",
    ),
    (
        "<multimap_table::ReadOnlyMultimapTable<K, V> as multimap_table::ReadableMultimapTable<K, V>>::range",
        "readPair",
    ),
    (
        "<multimap_table::MultimapTable<'_, K, V> as multimap_table::ReadableMultimapTable<K, V>>::range",
        "mutFull",
    ),
    (
        "<multimap_table::MultimapTable<'_, K, V> as multimap_table::ReadableMultimapTable<K, V>>::range",
        "mutPair",
    ),
    ("table::ReadableTableMetadata::is_empty", "mutEmpty"),
    ("table::ReadableTableMetadata::is_empty", "readEmpty"),
    ("multimap_table::ReadableMultimapTable::iter", "mutIter"),
    ("multimap_table::ReadableMultimapTable::iter", "readIter"),
];

type Slots = BTreeMap<mir::Local, String>;

fn load(s: &Slots, p: mir::Place<'_>) -> String {
    let mut x = s[&p.local].clone();
    for elem in p.projection {
        use mir::ProjectionElem::*;
        match elem {
            Deref => (),
            Downcast(_, v) => x.push_str(&format!("#{}", v.as_u32())),
            Field(f, _) => x.push_str(&format!(".{}", f.as_u32())),
            Index(i) => x.push_str(&format!("[{}]", s[&i])),
            _ => panic!("unexpected projection {elem:?}"),
        }
    }
    x
}

fn operand(s: &Slots, op: &mir::Operand<'_>) -> String {
    match op {
        mir::Operand::Copy(p) | mir::Operand::Move(p) => load(s, *p),
        mir::Operand::Constant(c) if matches!(c.const_.ty().kind(),ty::Ref(_, t, _) if t.is_str()) => {
            "text".into()
        }
        mir::Operand::Constant(c) => match c.const_ {
            mir::Const::Val(_, ty) if ty.is_bool() => c.const_.try_to_bool().unwrap().to_string(),
            mir::Const::Unevaluated(uc, _) if uc.promoted.is_some() => {
                format!("promoted{}", uc.promoted.unwrap().as_u32())
            }
            _ => format!("{c:?}"),
        },
        _ => panic!("unexpected operand {op:?}"),
    }
}

fn value(s: &Slots, rv: &mir::Rvalue<'_>) -> String {
    use mir::Rvalue::*;
    match rv {
        Use(a, _) => operand(s, a),
        Ref(_, _, p) => load(s, *p),
        Discriminant(p) => format!("tag({})", load(s, *p)),
        BinaryOp(op, args) => format!("{op:?}({},{})", operand(s, &args.0), operand(s, &args.1)),
        UnaryOp(op, a) => format!("{op:?}({})", operand(s, a)),
        Cast(mir::CastKind::IntToInt, a, _) => format!("cast({})", operand(s, a)),
        Aggregate(kind, fields) => {
            let args = fields.iter().map(|a| operand(s, a)).collect::<Vec<_>>().join(",");
            match &**kind {
                mir::AggregateKind::Adt(_, v, _, _, None) => format!("v{}({args})", v.as_u32()),
                mir::AggregateKind::Tuple => format!("({args})"),
                _ => panic!("unexpected aggregate {kind:?}"),
            }
        }
        _ => panic!("unexpected value {rv:?}"),
    }
}

struct Project<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a mir::Body<'tcx>,
    role: &'a str,
    calls: BTreeSet<String>,
    branches: BTreeSet<String>,
    errors: BTreeMap<String, String>,
}

impl Project<'_, '_> {
    fn path(
        &mut self,
        mut pc: mir::BasicBlock,
        mut s: Slots,
        mut seen: BTreeSet<mir::BasicBlock>,
    ) -> String {
        use mir::TerminatorKind::*;
        let mut actions = Vec::<String>::new();
        let end = loop {
            if !seen.insert(pc) {
                assert!(matches!(
                    (self.role, pc.as_u32()),
                    ("putPair", 63) | ("cutPair", 55) | ("removeAll", 23)
                ));
                break ".again".into();
            }
            let block = &self.body.basic_blocks[pc];
            assert!(!block.is_cleanup);
            for stmt in &block.statements {
                use mir::StatementKind::*;
                match &stmt.kind {
                    Assign(pair) => {
                        let x = value(&s, &pair.1);
                        if let Some(slot) = pair.0.as_local() {
                            s.insert(slot, x);
                        } else {
                            assert_eq!(load(&s, pair.0), "a1.1");
                            actions.push(
                                match x.as_str() {
                                    "AddWithOverflow(a1.1,const 1_u64).0" => "inc",
                                    "SubWithOverflow(a1.1,const 1_u64).0" => "dec",
                                    "SubWithOverflow(a1.1,c35).0" => "subtractGroup",
                                    _ => panic!("unexpected receiver write {x}"),
                                }
                                .into(),
                            );
                        }
                    }
                    StorageDead(l) | StorageLive(l) => {
                        s.remove(l);
                    }
                    PlaceMention(_) | Nop => (),
                    _ => panic!("unexpected statement {stmt:?}"),
                }
            }
            pc = match &block.terminator().kind {
                Return => {
                    let v = &s[&mir::RETURN_PLACE];
                    if let Some(source) = self.errors.get(v) {
                        break format!("error({source})");
                    }
                    break format!(".out .{}", reply(self.role, v));
                }
                Goto { target } | Drop { target, unwind: mir::UnwindAction::Unreachable, .. } => {
                    *target
                }
                Assert {
                    target, cond, expected, unwind: mir::UnwindAction::Unreachable, ..
                } => {
                    self.calls.insert(format!("{pc:?} check {}={expected}", operand(&s, cond)));
                    *target
                }
                Call {
                    func,
                    args,
                    destination,
                    target,
                    unwind: mir::UnwindAction::Unreachable,
                    ..
                } => {
                    let ty::FnDef(id, ga) = *func.ty(&self.body.local_decls, self.tcx).kind()
                    else {
                        panic!()
                    };
                    let inst = ty::Instance::try_resolve(
                        self.tcx,
                        TypingEnv::fully_monomorphized(),
                        id,
                        ga,
                    )
                    .unwrap()
                    .unwrap();
                    let name = self.tcx.def_path_str_with_args(inst.def_id(), inst.args);
                    let xs =
                        args.iter().map(|a| operand(&s, &a.node)).collect::<Vec<_>>().join(",");
                    self.calls.insert(format!("{pc:?} {name}({xs})"));
                    let Some(next) = target else { break ".abort".to_string() };
                    let result = format!("c{}", pc.as_u32());
                    let path = self.tcx.def_path_str(inst.def_id());
                    let op = path.rsplit("::").next().unwrap();
                    if op == "branch" {
                        assert!(name.contains(" as core::ops::Try>::branch"));
                        self.branches.insert(format!("tag({result})"));
                    } else if op == "from_residual" {
                        self.errors.insert(result, xs);
                    } else if let Some(act) = action(op, &xs) {
                        actions.push(act.into());
                    }
                    s.insert(destination.as_local().unwrap(), format!("c{}", pc.as_u32()));
                    *next
                }
                SwitchInt { discr, targets } => {
                    if targets.all_targets().iter().all(|p| *p == targets.otherwise()) {
                        pc = targets.otherwise();
                        continue;
                    }
                    let x = operand(&s, discr);
                    match x.as_str() {
                        "true" => targets.target_for_value(1),
                        "false" => targets.target_for_value(0),
                        _ => {
                            if x == "c215[const 0_usize]" {
                                let leaf =
                                    self.path(targets.target_for_value(1), s.clone(), seen.clone());
                                let branch = self.path(targets.target_for_value(2), s, seen);
                                break format!(".choose .leaf ({branch}) ({leaf})");
                            }
                            let a = self.path(targets.target_for_value(0), s.clone(), seen.clone());
                            let b = self.path(targets.target_for_value(1), s, seen);
                            if self.branches.contains(&x) {
                                // Both arms must terminate. A Break has to forward
                                // this residual through cleanup without a write.
                                let src = &x[4..x.len() - 1];
                                assert_eq!(b, format!("error({src}#1.0)"));
                                break format!(".attempt ({a})");
                            }
                            if matches!(
                                (self.role, x.as_str()),
                                ("putPair", "tag(c63)")
                                    | ("cutPair", "tag(c55)")
                                    | ("removeAll", "tag(c23)")
                            ) {
                                break format!(".each ({b}) ({a})");
                            }
                            break format!(".choose .{} ({a}) ({b})", decision(self.role, &x));
                        }
                    }
                }
                Unreachable => panic!("unreachable {pc:?}"),
                x => panic!("{x:?}"),
            };
        };
        actions.into_iter().rev().fold(end, |tail, a| format!(".emit .{a} ({tail})"))
    }
}

pub fn project<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>, role: &str) -> (String, String) {
    let mut p = Project {
        tcx,
        body,
        role,
        calls: BTreeSet::new(),
        branches: BTreeSet::new(),
        errors: BTreeMap::new(),
    };
    let slots =
        (1..=body.arg_count).map(|n| (mir::Local::from_usize(n), format!("a{n}"))).collect();
    let path = p.path(mir::START_BLOCK, slots, BTreeSet::new());
    (path, list(p.calls.into_iter().map(|x| literal(&x))))
}

// The call table retains the full resolved names and symbolic arguments.
// Classify only the observable effects. A change to a producer, consumer
// or non-observable service also changes the pinned projection digest.
fn action(op: &str, args: &str) -> Option<&'static str> {
    Some(match (op, args) {
        ("get", "a1.5,c0" | "a1.5,c1" | "a1.5,c269" | "a1.1,c0") => "lookup",
        ("insert", "a1.5,c88,c90" | "a1.5,c197,c199" | "a1.5,c70,c72" | "a1.5,c126,c128") => {
            "inline"
        }
        (
            "insert",
            "a1.5,c134,c136" | "a1.5,c164,c166" | "a1.5,c224,c226" | "a1.5,c148,c150"
            | "a1.5,c161,c163",
        ) => "publish",
        ("insert", "c121,c122,promoted3" | "c152,c154,promoted0" | "c213,c214,promoted5") => {
            "addMember"
        }
        ("remove", "c92,c94") => "cutMember",
        ("remove", "a1.5,c27" | "a1.5,c174" | "a1.5,c0") => "erase",
        ("append", "c59,c2,c68" | "c59,c2,c80" | "c190,c2,c192") => "appendNew",
        ("append", "c59,c74,c75" | "c52,c61,c62") => "appendOld",
        ("copy_from_slice", "c111,c29") => "promote",
        ("conditional_free", "a1.6,c213#1.0.0,c139,c140") => "freeRoot",
        ("push", "c9,c25#0.0") => "queue",
        ("insert_inner", "a1,a2,a3") => "put",
        ("remove_inner", "a1,a2,a3") => "cut",
        ("disarm", "c0") => "disarm",
        ("get_inner", "a1,a2") => "read",
        ("from_collection", "c2#0.0#1.0,c9,c10" | "c3#0.0#1.0,c0,c10") => "openGroup",
        ("from_collection_free_on_drop", "c2#0.0#1.0,c9,c37,c38,c39,c40") => "retire",
        (
            "new_subtree",
            "c48#0.0,const 0_u64,c50" | "c18#0.0,const 0_u64,c20" | "c18#0.0,const 0_u64,c0",
        ) => "empty",
        ("new_inline", "c9,a5") => "leafValues",
        ("new_subtree_free_on_drop", "c15#0.0,c1,a3,a4,a2,a5,a6") => "treeValues",
        ("new", "c2#0.0,c5" | "c1#0.0,c4") => "own",
        ("range_bounds", "a1.1,a2,a3" | "a1.5,a2,a3") => "scan",
        ("range_in_bounds", "a1,c0.0,c0.1") => "bounds",
        ("range", "a1,v0()") => "full",
        ("len", "a1") => "len",
        (
            "get" | "insert" | "remove" | "append" | "range_bounds" | "range_in_bounds" | "push"
            | "copy_from_slice" | "conditional_free",
            _,
        ) => panic!("unexpected {op}({args})"),
        _ => return None,
    })
}

fn decision(role: &str, x: &str) -> &'static str {
    match (role, x) {
        ("putPair", "c270")
        | ("getInner" | "readValues" | "removeAll", "tag(c2#0.0)")
        | ("mutValues", "tag(c3#0.0)") => "present",
        ("cutPair", "c208") => "missing",
        ("putPair", "tag(c25)")
        | ("cutPair", "tag(c12)")
        | ("removeAll", "tag(c11)")
        | ("retire", "tag(c3)") => "tree",
        ("putPair", "c33.1" | "c158") | ("cutPair", "tag(c22)") => "found",
        ("cutPair", "c98") => "absent",
        ("cutPair", "tag(c213)") => "live",
        ("cutPair", "Eq(c24,const 1_usize)") => "single",
        ("cutPair", "Ne(c55#1.0,c22#1.0)") => "other",
        ("putPair", "Eq(c63#1.0,c33.0)") => "atSlot",
        ("putPair", "Eq(c33.0,c66)") => "atEnd",
        ("putPair", "Eq((c126,c33.1).0,(c126,c33.1).1)") => "agree",
        ("putPair", "c53") => "fits",
        ("putPair", "Lt(c48,Div(c49,const 2_usize))" | "Lt(c181,Div(c182,const 2_usize))")
        | ("cutPair", "Lt(c119,Div(c120,const 2_usize))") => "small",
        _ => panic!("unexpected test {role} {x}"),
    }
}

fn reply(role: &str, v: &str) -> &'static str {
    match (role, v) {
        ("putPair" | "cutPair", "v0(true)") => "yes",
        ("putPair" | "cutPair", "v0(false)") => "no",
        ("putPair", "v0(c33.1)" | "v0(c158)") => "found",
        ("mutCount", "v0(a1.1)") | ("readCount", "v0(a1.2)") => "count",
        ("mutEmpty" | "readEmpty", "v0(Eq(c1#0.0,const 0_u64))") => "zero",
        ("mutIter" | "readIter", "c0")
        | (
            "insertPair" | "removePair" | "mutGroups" | "readGroups" | "readPair" | "mutPair"
            | "mutFull" | "readFull",
            "c1",
        ) => "forward",
        ("mutValues", "v0(c20)")
        | ("readValues" | "getInner", "v0(c23)")
        | ("removeAll", "v0(c53)") => "empty",
        ("mutValues" | "getInner" | "readValues", "v0(c12#0.0)") | ("removeAll", "v0(c42#0.0)") => {
            "group"
        }
        ("getOwned", "v0(c7)") | ("ownedPair" | "ownedFull" | "rangeOwned", "v0(c8)") => "owned",
        ("mutBounds" | "readBounds", "v0(c8)") => "range",
        ("retire", "v0(c10)") => "inline",
        ("retire", "v0(c32)") => "tree",
        _ => panic!("unexpected result {role} {v}"),
    }
}
