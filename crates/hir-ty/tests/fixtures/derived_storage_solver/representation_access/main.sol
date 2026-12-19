pragma solcore;

pragma no-patterson-condition;
pragma no-bounded-variable-condition;
pragma no-coverage-condition;
pragma no-generic-instance-for Leaf;

import { Generic } from std.Generic;

trait StorageDeriving<self> {}
trait StorageSize<self> {}
trait CanStore<slot, value> {}
trait CanWrite<slot, value> {}

enum storage<t> {
    storage(word)
}

enum Leaf<a> {
    Leaf(a)
}

impl StorageSize<word> {}
impl CanStore<storage<word>, word> {}
impl CanWrite<storage<word>, word> {}
impl CanStore<storage<Leaf<word>>, Leaf<word>> {}
impl CanWrite<storage<Leaf<word>>, Leaf<word>> {}
impl CanWrite<storage<Leaf<bool>>, Leaf<bool>> {}

enum Outer {
    Outer(Fixed)
}
enum Fixed {
    Fixed(Leaf<word>)
}
enum WriteOnly {
    WriteOnly(Leaf<bool>)
}
enum Open<a> {
    Open(Leaf<a>)
}

enum Both {
    Both(word)
}
impl CanStore<storage<Both>, Both> {}
impl CanWrite<storage<Both>, Both> {}

enum Ambiguous {
    Ambiguous(Both)
}

enum Manual {
    Manual(Both)
}
impl CanStore<storage<Manual>, Manual> {}
impl CanWrite<storage<Manual>, Manual> {}

enum ViaManual {
    ViaManual(Manual)
}

pragma no-generic-instance-for Link;
enum Link<a> {
    Link(word)
}
impl<a> CanStore<storage<Link<a>>, Link<a>> where storage<a>: CanStore<a> {}
impl<a> CanWrite<storage<Link<a>>, Link<a>> where storage<a>: CanWrite<a> {}

enum Left {
    Left(Link<Right>)
}
enum Right {
    Right(Link<Left>)
}
impl CanStore<storage<Left>, Left> {}
impl CanStore<storage<Right>, Right> {}

trait Seed<t> {}
impl Seed<Seeded> {}
default impl<a> CanStore<storage<a>, a> where a: Seed {}

enum Seeded {
    Seeded(Link<Dependent>)
}
enum Dependent {
    Dependent(Link<Seeded>)
}

enum ViaLeft {
    ViaLeft(Left)
}
