pragma solcore;
import {mapping as NominalMap} from maptype;
enum Proxy<t> {
    Proxy
}
trait Typedef<abs, rep> {
    function abs(x: rep) returns (abs);
    function rep(x: abs) returns (rep);
}

default impl<t> Typedef<t, t> {
    function abs(x: t) returns (t) {
        return x;
    }
    function rep(x: t) returns (t) {
        return x;
    }
}
enum storage<t> {
    storage(word)
}
impl<t> Typedef<storage<t>, word> {
    function abs(x: word) returns (storage<t>) {
        return storage(x);
    }

    function rep(x: storage<t>) returns (word) {
        match (x) {
            case storage(w) {
                return w;
            }
        }
    }
}
trait StorageSize<self> {
    function size(x: Proxy<self>) returns (word);
}
impl<index, member> StorageSize<NominalMap<index, member>> {
    function size(x: Proxy<NominalMap<index, member>>) returns (word) {
        return 1;
    }
}

function mappingSugar<k, v>(x: mapping(k => v)) returns (mapping(k => v)) { return x; }

function qualifiedWord(x: storage<word>) returns (word) {
    match (x) {
        case storage.storage(w) {
            return w;
        }
    }
}

function groupedWord(x: storage<word>) returns (word) {
    match (x) {
        case (storage(w)) {
            return w;
        }
    }
}
