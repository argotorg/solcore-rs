pragma solcore;

import { memory, storage, CanStore, CanWrite } from std;

enum Blob {}

impl CanWrite<storage<Blob>, memory<Blob>> {
    function write(dst: storage<Blob>, value: memory<Blob>) returns () {
        return ();
    }
}

impl CanStore<storage<Blob>, memory<Blob>> {
    function store(dst: storage<Blob>, value: memory<Blob>) returns () where storage<Blob>: CanWrite<memory<Blob>> {
        CanWrite.write(dst, value);
    }
    function load(dst: storage<Blob>) returns (memory<Blob>) {
        return memory(0);
    }
}

contract C {
    value: Blob;

    function write(src: memory<Blob>) returns () {
        value = src;
        return ();
    }

    function read() returns (memory<Blob>) {
        return value;
    }
}
