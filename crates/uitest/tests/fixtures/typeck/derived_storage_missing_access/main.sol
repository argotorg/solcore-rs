pragma solcore;

import * from std;
import * from std.Generic;
import * from std.StorageGeneric;

enum Buffer {
    Buffer(uint256[])
}

enum Table {
    Table(mapping(uint256 => uint256))
}

enum Box<a> {
    Box(a)
}

function read(p: storage<Buffer>) returns (Buffer) {
    return CanStore.load(p);
}

function write(p: storage<Table>, v: Table) {
    CanWrite.write(p, v);
}

function store(p: storage<Buffer>, v: Buffer) {
    CanStore.store(p, v);
}

function reader() returns (function (storage<Table>) returns (Table)) {
    return CanStore.load;
}

function readBox(p: storage<Box<Table>>) returns (Box<Table>) {
    return CanStore.load(p);
}

struct Choice {
    value: word;
}

impl CanStore<storage<Choice>, Choice> {
    function load(p: storage<Choice>) returns (Choice) {
        return Choice(0);
    }
    function store(p: storage<Choice>, v: Choice) where storage<Choice>: CanWrite<Choice> {
        CanWrite.write(p, v);
    }
}

enum Wrapper {
    Wrapper(Choice)
}

function readWrapper(p: storage<Wrapper>) returns (Wrapper) {
    return CanStore.load(p);
}

function writeWrapper(p: storage<Wrapper>, v: Wrapper) {
    CanWrite.write(p, v);
}
