//! Sorted lists used as small maps and sets. The states of a path have at most
//! a few hundred entries and are copied, compared and merged far more often
//! than they change, which contiguous memory makes fast.

/// A map from small keys, ordered by key.
#[derive(Debug, Clone, PartialEq)]
pub struct Table<K, V>(Vec<(K, V)>);

impl<K, V> Default for Table<K, V> {
    fn default() -> Self {
        Table(vec![])
    }
}

impl<K: Copy + Ord, V> Table<K, V> {
    /// From entries that are sorted already, without duplicate keys.
    pub fn sorted(entries: Vec<(K, V)>) -> Self {
        debug_assert!(entries.windows(2).all(|w| w[0].0 < w[1].0));
        Table(entries)
    }

    fn find(&self, k: K) -> Result<usize, usize> {
        self.0.binary_search_by(|e| e.0.cmp(&k))
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn get(&self, k: K) -> Option<&V> {
        self.find(k).ok().map(|i| &self.0[i].1)
    }

    pub fn get_mut(&mut self, k: K) -> Option<&mut V> {
        self.find(k).ok().map(|i| &mut self.0[i].1)
    }

    pub fn contains(&self, k: K) -> bool {
        self.find(k).is_ok()
    }

    pub fn insert(&mut self, k: K, v: V) {
        match self.find(k) {
            Ok(i) => self.0[i].1 = v,
            Err(i) => self.0.insert(i, (k, v)),
        }
    }

    /// Only if there is none yet; returns whether that was so.
    pub fn insert_new(&mut self, k: K, v: V) -> bool {
        let place = self.find(k);
        if let Err(i) = place {
            self.0.insert(i, (k, v));
        }
        place.is_err()
    }

    pub fn remove(&mut self, k: K) -> Option<V> {
        self.find(k).ok().map(|i| self.0.remove(i).1)
    }

    pub fn retain(&mut self, mut keep: impl FnMut(K, &V) -> bool) {
        self.0.retain(|(k, v)| keep(*k, v));
    }

    pub fn retain_mut(&mut self, mut keep: impl FnMut(K, &mut V) -> bool) {
        self.0.retain_mut(|(k, v)| keep(*k, v));
    }

    pub fn iter(&self) -> impl Iterator<Item = (K, &V)> {
        self.0.iter().map(|(k, v)| (*k, v))
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = (K, &mut V)> {
        self.0.iter_mut().map(|(k, v)| (*k, v))
    }

    pub fn keys(&self) -> impl Iterator<Item = K> + '_ {
        self.0.iter().map(|e| e.0)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.0.iter().map(|e| &e.1)
    }

    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.0.iter_mut().map(|e| &mut e.1)
    }
}

impl<K, V> IntoIterator for Table<K, V> {
    type Item = (K, V);
    type IntoIter = std::vec::IntoIter<(K, V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

/// The entries of two tables side by side, by key.
pub fn both<'a, K: Copy + Ord, V>(
    a: &'a Table<K, V>,
    b: &'a Table<K, V>,
) -> impl Iterator<Item = (K, Option<&'a V>, Option<&'a V>)> {
    let (mut a, mut b) = (&a.0[..], &b.0[..]);
    std::iter::from_fn(move || {
        let (x, y) = (a.first(), b.first());
        let k = match (x, y) {
            (None, None) => return None,
            (Some(x), None) => x.0,
            (None, Some(y)) => y.0,
            (Some(x), Some(y)) => x.0.min(y.0),
        };
        let x = x.filter(|x| x.0 == k);
        let y = y.filter(|y| y.0 == k);
        a = &a[usize::from(x.is_some())..];
        b = &b[usize::from(y.is_some())..];
        Some((k, x.map(|x| &x.1), y.map(|y| &y.1)))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn table(keys: &[(u32, char)]) -> Table<u32, char> {
        let mut t = Table::default();
        for (k, v) in keys {
            t.insert(*k, *v);
        }
        t
    }

    #[test]
    fn stays_sorted_and_keeps_one_entry_per_key() {
        let mut t = table(&[(5, 'a'), (1, 'b'), (3, 'c'), (5, 'd')]);
        assert_eq!(t.0, [(1, 'b'), (3, 'c'), (5, 'd')]);
        assert!(!t.insert_new(3, 'x') && t.insert_new(4, 'y'));
        assert_eq!(
            (t.get(3), t.get(4), t.get(2)),
            (Some(&'c'), Some(&'y'), None)
        );
        assert_eq!((t.remove(1), t.remove(2)), (Some('b'), None));
        t.retain(|k, _| k != 4);
        assert_eq!(t.0, [(3, 'c'), (5, 'd')]);
    }

    #[test]
    fn two_tables_side_by_side() {
        let (a, b) = (
            table(&[(1, 'a'), (3, 'b')]),
            table(&[(2, 'c'), (3, 'd'), (4, 'e')]),
        );
        let all: Vec<_> = both(&a, &b)
            .map(|(k, x, y)| (k, x.copied(), y.copied()))
            .collect();
        assert_eq!(
            all,
            [
                (1, Some('a'), None),
                (2, None, Some('c')),
                (3, Some('b'), Some('d')),
                (4, None, Some('e'))
            ]
        );
    }
}
