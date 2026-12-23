//! The abstract syntax tree of a pattern, as the parser builds it.
//!
//! An arena (`ARCHITECTURE.md`, "IR"): nodes in one `Vec`, indexed by
//! `u32`, each with its byte span in the pattern and its parent; the child
//! lists of concatenations and alternations in a side vector, the items of
//! classes in another. Nodes are created bottom-up, so **every child has a
//! smaller index than its parent** and the root is the last node, which
//! lets later passes walk the tree with loops over indices and no recursion.
//!
//! The tree keeps the source's structure (non-capturing groups and
//! modifier groups included) so that early errors that depend on it
//! (MightBothParticipate) can be checked and spans reported; lowering into
//! the IR (`ir.rs`) drops what matching does not need.

use alloc::string::String;
use alloc::vec::Vec;

// Verus only (P3): erased by plain rustc.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// An index into [`Ast::nodes`].
pub(crate) type NodeId = u32;

/// The parent of the root.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const NO_PARENT: NodeId = u32::MAX;

/// The bit of the `i` modifier in a [`NodeKind::Modified`] list.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const FLAG_I: u8 = 1;
/// The bit of the `m` modifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const FLAG_M: u8 = 2;
/// The bit of the `s` modifier.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const FLAG_S: u8 = 4;

/// A parsed pattern.
#[derive(Clone, Debug)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Ast {
    /// Every node; children before parents, the root last.
    pub(crate) nodes: Vec<Node>,
    /// The child lists of [`NodeKind::Concat`] and [`NodeKind::Alt`].
    pub(crate) children: Vec<NodeId>,
    /// The items of [`NodeKind::Class`].
    pub(crate) class_items: Vec<ClassItem>,
    /// The root node.
    pub(crate) root: NodeId,
    /// The number of capturing groups; they are numbered 1 to this, in the
    /// order of their `(` (CountLeftCapturingParensBefore).
    pub(crate) group_count: u32,
    /// The named groups: (name, group index), sorted by name and then by
    /// index. A name appears more than once only for groups that cannot
    /// both participate, so each name's groups are one contiguous run,
    /// which every [`NodeKind::NamedBackref`] of the name shares.
    pub(crate) names: Vec<(String, u32)>,
}

/// A node and where it came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Node {
    pub(crate) kind: NodeKind,
    /// Byte offset of the node's first character in the pattern.
    pub(crate) start: u32,
    /// Byte offset just past the node's last character.
    pub(crate) end: u32,
    /// The enclosing node, [`NO_PARENT`] for the root.
    pub(crate) parent: NodeId,
}

/// What a node is. Child references are [`NodeId`]s; lists are
/// `(first, len)` into [`Ast::children`] or [`Ast::class_items`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum NodeKind {
    /// The empty alternative, or an empty group body.
    Empty,
    /// One code point: a PatternCharacter or a CharacterEscape (which may be
    /// a lone surrogate, from `\uD800`).
    Char(u32),
    /// `.`.
    Dot,
    /// `\d`, `\D`, `\s`, `\S`, `\w`, `\W` outside a class.
    Perl(Perl),
    /// `\p{...}` or `\P{...}` outside a class.
    Property(Property),
    /// `[...]` or `[^...]`.
    Class { negated: bool, first: u32, len: u32 },
    /// `^`, `$`, `\b`, `\B`.
    Assert(Assertion),
    /// A sequence of two or more terms.
    Concat { first: u32, len: u32 },
    /// Two or more alternatives.
    Alt { first: u32, len: u32 },
    /// `(...)`, `(?<name>...)` (`capture` is the group index, from 1) or
    /// `(?:...)` (`capture` is `None`).
    Group { capture: Option<u32>, body: NodeId },
    /// `(?ims-ims:...)` with at least one modifier: the bits added and
    /// removed ([`FLAG_I`], [`FLAG_M`], [`FLAG_S`]).
    Modified { add: u8, remove: u8, body: NodeId },
    /// `(?=...)`, `(?!...)`, `(?<=...)`, `(?<!...)`.
    Look {
        behind: bool,
        negative: bool,
        body: NodeId,
    },
    /// A quantified atom. The bounds are the decimal values as written,
    /// saturated at `u64::MAX` (the specification allows any number of
    /// digits; anything that large is refused by the expanded-size limit).
    Repeat {
        min: u64,
        max: Option<u64>,
        greedy: bool,
        body: NodeId,
    },
    /// `\1`, `\2`, ...: a DecimalEscape, already checked against the group
    /// count.
    Backref(u32),
    /// `\k<name>`: the groups of that name, `(first, len)` into
    /// [`Ast::names`] (that name's run, in increasing group order). Every
    /// reference to a name shares its run: nothing is copied per reference.
    NamedBackref { first: u32, len: u32 },
}

/// A CharacterClassEscape other than `\p`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Perl {
    Digit,
    NotDigit,
    Space,
    NotSpace,
    Word,
    NotWord,
}

/// `\p{...}` or `\P{...}` (UnicodePropertyValueExpression), its name and
/// value resolved by the parser against the Unicode tables
/// (`unicode/mod.rs`), which is where its early errors are decided.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct Property {
    /// `\P` rather than `\p`.
    pub(crate) negated: bool,
    /// The property value named.
    pub(crate) value: crate::unicode::Property,
}

/// An assertion that is not a lookaround.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum Assertion {
    /// `^`.
    Start,
    /// `$`.
    End,
    /// `\b`.
    WordBoundary,
    /// `\B`.
    NotWordBoundary,
}

/// One item of a character class (ClassContents).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) enum ClassItem {
    /// One code point.
    Char(u32),
    /// `x-y`, with x <= y (checked by the parser).
    Range(u32, u32),
    /// `\d`, `\s`, `\w` and their complements.
    Perl(Perl),
    /// `\p{...}` or `\P{...}`.
    Property(Property),
}

impl Ast {
    /// The children of a `Concat` or `Alt` node's list.
    // Verus (P3b): the list itself, when it lies within `children`.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            first + len <= self.children.len()
                ==> r@ == self.children@.subrange(first as int, first + len),
    ))]
    pub(crate) fn list(&self, first: u32, len: u32) -> &[NodeId] {
        let first = first as usize;
        self.children
            .get(first..first.saturating_add(len as usize))
            .unwrap_or(&[])
    }

    /// The named groups a `NamedBackref` node reads: (name, group index).
    #[cfg(test)]
    pub(crate) fn named(&self, first: u32, len: u32) -> &[(String, u32)] {
        let first = first as usize;
        self.names
            .get(first..first.saturating_add(len as usize))
            .unwrap_or(&[])
    }

    /// The items of a `Class` node.
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn items(&self, first: u32, len: u32) -> &[ClassItem] {
        let first = first as usize;
        self.class_items
            .get(first..first.saturating_add(len as usize))
            .unwrap_or(&[])
    }
}

// Verus only (P3): the tree's shape, which the parser establishes (its
// `parse` ensures `Ast::wf`); erased by plain rustc.
#[cfg(verus_keep_ghost)]
verus! {
impl Ast {
    /// The root is a node, and every child comes before its parent.
    pub(crate) open spec fn wf(&self) -> bool {
        &&& self.root < self.nodes@.len()
        &&& children_before(self.nodes@, self.children@)
    }
}

/// Every node's children (a list within `children`, or a body) come before
/// it: "children before parents", which lets a walk over the tree end.
pub(crate) open spec fn children_before(nodes: Seq<Node>, children: Seq<NodeId>) -> bool {
    forall|i: int| 0 <= i < nodes.len() ==> kind_below(#[trigger] nodes[i].kind, i, children)
}

/// The children of a node of kind `k` at index `i` come before it, and its
/// list lies within `children`.
pub(crate) open spec fn kind_below(k: NodeKind, i: int, children: Seq<NodeId>) -> bool {
    match k {
        NodeKind::Concat { first, len } => list_below(first, len, i, children),
        NodeKind::Alt { first, len } => list_below(first, len, i, children),
        NodeKind::Group { body, .. } => body < i,
        NodeKind::Modified { body, .. } => body < i,
        NodeKind::Look { body, .. } => body < i,
        NodeKind::Repeat { body, .. } => body < i,
        _ => true,
    }
}

/// The list `first..first + len` lies within `children`, each entry below
/// `i`.
pub(crate) open spec fn list_below(first: u32, len: u32, i: int, children: Seq<NodeId>) -> bool {
    &&& first + len <= children.len()
    &&& forall|j: int| first <= j < first + len ==> #[trigger] children[j] < i
}

impl Ast {
    /// What the parser's checks give that lowering hands on to the
    /// backreference class check (P3b, the class check): every
    /// repetition's minimum at most its maximum (`{n,m}` with n > m is an
    /// early error), and the group count at most `isize::MAX` (each group
    /// read its `(` of a pattern of at most `isize::MAX` bytes), so that
    /// one more fits a `usize`.
    pub(crate) open spec fn ordered(&self) -> bool {
        &&& repeats_ordered(self.nodes@)
        &&& self.group_count <= isize::MAX
    }
}

/// Every repetition's minimum is at most its maximum.
pub(crate) open spec fn repeats_ordered(nodes: Seq<Node>) -> bool {
    forall|i: int| 0 <= i < nodes.len() ==> repeat_ordered(#[trigger] nodes[i].kind)
}

/// A repetition's minimum is at most its maximum, if it has one.
pub(crate) open spec fn repeat_ordered(k: NodeKind) -> bool {
    match k {
        NodeKind::Repeat { min, max, .. } => max matches Some(m) ==> min <= m,
        _ => true,
    }
}
} // verus!
